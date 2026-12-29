# Carbon Parallel Bootstrap & Bug-Fix Execution Plan on `release/1.0.0` (Linux `x86_64`)

**Created:** 2026-12-25  
**Last Updated:** 2026-12-29 (at `e0b8367e96`, **COMPLETE — FULL PHASE 4 + STAGE 5 + SLIM ACCEPTANCE + INTERNAL-LINKER GATE PASS**)  
**Target Branch:** `release/1.0.0` (campaign start `b3722b5299`, PR `#20726`)  
**Host Environment:** Linux `x86_64`, 32 CPUs, 183 GiB RAM, Clang/LLD 23.1.9, Rust 1.100.0-nightly  
**Bootstrap Producer:** Pure-Simple `rc-1.0.0-rc.85` (`simple-runtime`, `source_revision=03cbe1003403ce6e593daaace6904a69b4501503`) + freshly compiled `release/1.0.0` `--profile bootstrap` `libsimple_runtime.a` (`lto=off`, `runtime-symbol-table`) + freshly compiled `release/1.0.0` Rust seed (`simple-driver --features llvm`)

### Campaign Progress Snapshot (2026-12-26)

| Metric | Value | Notes |
|--------|-------|-------|
| **Carbon Linux `x86_64` Lane PRs Merged** | **82 PRs** (`#20726`..`#21292`) | Includes 4 P0 bootstrap blockers fixed (`#21114`, `#21146`, `#21194`, `#21292`) |
| **Bugs Closed by Carbon Linux Lanes** | **199+ bugs** | All closed with distinct passing `reproducer=` and `prevention=` `*_spec.spl` evidence |
| **Compiler / Security / Stdlib Fixes in `verification_pending` queued for Post-P4 Closure Sweep** | **38+ bugs** | Includes the 12 newly promoted fixes from PRs `#21109`, `#21134`, `#21138`, `#21153`, `#21155`, `#21166`, `#21181` plus `native_build_reverse_reference_facts_freed_with_typecheck_scope_2026-12-24` and `ftp_client_step_blocks_in_connect_and_lookup_2026-12-24` |
| **Remaining Open P0s (`doc/08_tracking/bug/db/`)** | **1 open + 2 `verification_pending`** | `seed_llvm_imported_return_type_lost_2026-12-25` (open), `native_parameter_struct_fields_all_read_at_offset_zero_2026-12-24` (`verification_pending`), `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` (`verification_pending`) |
| **Live Bootstrap Status (`wt-rel100-bootstrap`)** | **P3a COMPLETE & HELLO GATE PASS; P3b LIVE** | **P3a**: `build/phased-selfhost/phase3-a/simple-relinked` (`92 MiB`, `sha256: 474eb903a590da037b44e2bfb2b897da7c763cbafe79aaaccaeafc4abb74c9e1`, `--version` -> `Simple v1.0.0-rc.1`, native ELF Hello `23K` -> `hello`, exit 0), relinked from verified P3a `.a` archives with all 336 `__module_init_*` calls + 4 P0 bootstrap blocker fixes (`#21114`, `#21146`, `#21194`, `#21292`). **P3b LIVE** on `4b545a5caf` with freshly rebuilt `--profile bootstrap` `libsimple_runtime.a` (`lto=off`, `runtime-symbol-table`) strictly in canonical default **`--compile-mode=file`** (`file -> obj`, `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=100000000`, `--threads=12`). **P4a -> P4b + Stage 5 + `check-slim-core-acceptance.shs`** queued immediately on P3b PASS, strictly in canonical default **`--compile-mode=file`**. |

---

## Live Bootstrap Strategy & Chained `P3a -> P3b -> P4a -> P4b + Stage 5` Execution Graph

### Why P3a Uses a Single-MIR-Worker Shard Bridge

An overnight multi-shard P3a attempt exhausted host RAM under parallel MIR shard workers because each concurrent MIR shard pays `mir_setup` memory independently. To eliminate OOM risk while preserving warm frontend/HIR cache reuse, P3a runs as a **crash-proof 1-MIR-worker shard bridge** (`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=140000000`, `SIMPLE_MIR_SHARD_WORKER_KB=80000000`, `SIMPLE_MIR_SHARD_COUNT=1`):

- Forces strictly **1 MIR worker** (paying `mir_setup` once: ~95–114 GiB peak resident, >70 GiB RAM headroom on the 183 GiB host).
- Keeps **12-way `llc` codegen parallelism** in `native_compile` (`--threads=12`).
- Uses `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1 --compile-mode=shard` **solely as the one-time P3a bridge** from `rc.85`; once `phase3-a/simple` links, all subsequent stages (`P3b`, `P4a`, `P4b`, Stage 5) run in **default `--compile-mode=file`** (`file -> obj`).

### Chained Automated Pipeline (`wt-rel100-bootstrap`)

```text
[STEP 1: P3a Bridge — COMPLETE & HELLO GATE PASS]
  Relinked from verified P3a .a archives with all 336 __module_init_* calls + 4 P0 fixes (#21114, #21146, #21194, #21292):
  build/phased-selfhost/phase3-a/simple-relinked (92 MiB)
  sha256: 474eb903a590da037b44e2bfb2b897da7c763cbafe79aaaccaeafc4abb74c9e1
  --version -> Simple v1.0.0-rc.1 | native ELF Hello (23K) -> "hello" (exit 0)
      │
      ▼
[STEP 2: P3b LIVE on 4b545a5caf in CANONICAL DEFAULT --compile-mode=file]
  Freshly rebuilt --profile bootstrap libsimple_runtime.a (lto=off, runtime-symbol-table)
  SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=100000000
  sh scripts/bootstrap/build-phase3-phase4.shs \
    --phase=p3b --compile-mode=file \
    --p3a-bin=.../phase3-a/simple-relinked \
    --runtime-path=.../build/seed-runtime \
    --source-root=/home/yoon/dev/wt-rel100-bootstrap \
    --build-root=.../build/phased-selfhost --threads=12 --non-interactive
      │  outputs: build/phased-selfhost/phase3-b/simple + sha256
      ▼
[STEP 3: P4a -> P4b + Stage 5 Essentials in CANONICAL DEFAULT --compile-mode=file]
  SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=100000000
  sh scripts/bootstrap/build-phase3-phase4.shs \
    --phase=p4 --compile-mode=file \
    --p3b-bin=.../phase3-b/simple \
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

## 4 P0 Bootstrap Blockers Resolved (P3a -> P3b)

Four P0 bootstrap blockers surfaced while relinking `phase3-a/simple-relinked` and starting `P3b` in canonical default `--compile-mode=file`, and all four are fixed and merged on `release/1.0.0`:

1. **`#21114` (`P0-LIBSTATIC`) — `library-unit-static` 336 `__module_init_*` calls + scalar `trace_policy.spl`**: Ensured `library-unit-static` archives wire all 336 `__module_init_*` calls into the linked executable and eliminated non-scalar static init failure in `trace_policy.spl`, unblocking `phase3-a/simple-relinked` startup and Hello gate pass.
2. **`#21146` (`BOOT-RC85`) — `MirLowering` 166-field explicit prefix for pre-fix `rc85` producer**: Spelled out the explicit 166-field `MirLowering` constructor prefix so the pre-fix `rc.85` producer initializes every field at its true offset without relying on omitted default fields.
3. **`#21194` (`BOOT-ENVID`) — Tuple-array HOF MIR lowering (`hof_elem_is_tuple_v1`) + `native_build_environment_identity.spl`**: Fixed higher-order-function MIR lowering over tuple-element arrays via `hof_elem_is_tuple_v1` and hardened `native_build_environment_identity.spl` against tuple-array mis-lowering in `P3b` `--compile-mode=file`.
4. **`#21292` (`BOOT-PWTYPE`) — Enum-payload-array HOF MIR lowering (`hof_element_is_pointer_word_v1`) + `write_without_mut_v1.spl`**: Fixed higher-order-function MIR lowering over enum-payload arrays via `hof_element_is_pointer_word_v1` and fixed `write_without_mut_v1.spl`, unblocking `P3b` `--compile-mode=file` on `4b545a5caf`.

---

## Parallel Bug & TODO Execution Waves

Each lane operates in a dedicated disposable git worktree branched from `origin/release/1.0.0` with non-overlapping file ownership and zero heavy parallel builds while `wt-rel100-bootstrap` occupies host RAM.

| Wave / Lane | Status | Landed PRs | Scope & Key Outcomes |
|-------------|--------|------------|----------------------|
| **Lane B** (`wt-rel100-bootstrap`) | **LIVE (P3b `--compile-mode=file` on `4b545a5caf`)** | `#20762`, `#21114`, `#21146`, `#21194`, `#21292` | P3a COMPLETE & Hello gate PASS (`phase3-a/simple-relinked`, `92 MiB`); **P3b LIVE** on `4b545a5caf` strictly in canonical default `--compile-mode=file` with `--profile bootstrap` `libsimple_runtime.a`; `P4a -> P4b + Stage 5 + check-slim-core-acceptance.shs` queued immediately on P3b PASS. |
| **Wave 1 — Carbon Gate, SDK & Easy P3/P4** (`S1`, `S2`, `E1`–`E7`) | **DONE** | `#20726`, `#20728`, `#20731`, `#20733`, `#20735`, `#20743`, `#20752`, `#20765`, `#20772`, `#20792`, `#20805`, `#20830`, `#21079` | Closed all 4 Carbon version-gate bugs, symlink-safe library POSIX launchers, SDK `rc.2` follow-up tracking, C-backend symbol sanitization, flat-pool text slot validation, test-runner/stable-mode guards, `ld.lld` alias + Stage 2 triage. |
| **Wave 2 — Compiler HIR / MIR / Backend Core** (`C1`–`C15`, `F1`–`F5`) | **DONE** | `#20729`, `#20739`, `#20745`, `#20746`, `#20748`, `#20754`, `#20755`, `#20757`, `#20767`, `#20769`, `#20771`, `#20776`, `#20784`, `#20794`, `#20806`, `#20819`, `#20821`, `#20826`, `#20832`, `#20834`, `#20941`, `#20947`, `#20957` | Fixed `if-val` seed parity, `.?` match-arm lowering, unknown named ctor args (`E_CTOR_UNKNOWN_FIELD`), Cranelift bool/f32 widths, generic class/enum ABI & `Slot<T>` coalesce, AOP `after_error` weaving, `@cfg` multiline comments/combinators, `u64` compound ops, COFF weak extern check, HIR interpreter `[u64]`/dict/trait/float bugs. |
| **Wave 3 — Stdlib, Runtime, MCP & Security** (`L1`–`L14`, `M1`, `R2CT`, `R3C`) | **DONE** | `#20737`, `#20741`, `#20749`, `#20758`, `#20782`, `#20938`, `#20948`, `#20968`, `#20980`, `#20981`, `#20996`, `#21013`, `#21026`, `#21031`, `#21033`, `#21050`, `#21061` | Fixed base64/HTTP2/TLS alerts/constant-time secret comparisons (`R2CT`), 5 `R3C` seed regression specs, PureDatabase WAL recovery, FTP download caps & in-place password wiping, FAT32 cluster/dir handle safety, `SecretBytes` credential store, `Array.remove` bounds, SHB v4 signatures, MCP query handler imports. |
| **Wave 4 — Compiler P2/P3 Deep Sweep & Red-Spec Recovery** (`C16`–`C29`, `T1`, `PLAN`, hygiene/reseal) | **DONE** | `#20984`, `#20989`, `#20991`, `#21002`, `#21018`, `#21024`, `#21040`, `#21049`, `#21051`, `#21057`, `#21066`, `#21069`, `#21073`, `#21075`, `#21080`, `#21084`, `#21090`, `#21099`, `#21104` | Fixed selected-export sibling cycles, `@cfg` inside triple-quoted text, `if-val`/COFF/depgraph, top-level `loop`/`with` & `SPL-PAT-001`, wildcard match on builtin reads & `W-MATCH-OPT-NO-EMPTY`, `u64` pow `>= 2^63`, optional ctor arg rejection, generic enum/lambda float return inference, unmatched AOP warnings, `f32` UFCS/narrowing, AOP denial ownership release & FAT32 dir cache (`#21084`), Carbon plan sync (`#21090`), spec summary/TODO triage (`#21099`, `T1`), and all 4 red compiler specs (`#21104`, `C29`). |
| **Wave 5 — Bootstrap P0 Unblockers & Deep Compiler/SDK/Stdlib Sweep** (`C30`–`C37`, `L15`–`L18`, `SDK-2`, `P0-LIBSTATIC`, `BOOT-RC85`, `BOOT-ENVID`, `BOOT-PWTYPE`) | **DONE** | `#21106`, `#21109`, `#21114`, `#21115`, `#21120`, `#21134`, `#21138`, `#21141`, `#21146`, `#21153`, `#21155`, `#21166`, `#21175`, `#21181`, `#21191`, `#21194`, `#21292` | Resolved all 4 P0 bootstrap blockers (`#21114`, `#21146`, `#21194`, `#21292`); fixed `nogc`/unit-cast (`#21106`), `text_accum` CFG & `typecheck_scope` unit queues (`#21109`), SPK manifest (`#21115`), MIME/PureDB/LSP (`#21120`), `if val` plain-value error promotion (`#21134`), `list.count`/user `eq`/temporary mutation (`#21138`), PureDB/theme specs (`#21141`), private unimported call/nested src/formula (`#21153`), DirectX/WM/uname (`#21155`), MC/DC streaming & named spec matcher trait (`#21166`), dict/proc/WM (`#21175`), MIR default-pad/split-impl/i686 (`#21181`), and placeholder lambdas (`#21191`). |
| **Active — Lane P1-SEED-1** (`wt-rel100-p1-seed-1`) | **IN PROGRESS** | — | Fixing `simple_run_spec_with_own_main_exits_zero_2026-12-24` and `lambda_parameter_loses_against_function_imported_by_caller_2026-12-24`. |
| **Active — Lane PLAN-2** (`wt-rel100-plan-2`) | **IN PROGRESS** | This PR | Pure documentation sync of this Carbon plan to `4b545a5caf` (`#21292`) and P3b LIVE status (zero builds). |
| **Queued — Remaining P1/P2 & Open TODO Targets** | **QUEUED (post-P4 / parallel light lanes)** | — | Remaining open P1/P2 compiler/stdlib rows (`named_arg_function_value_warning_gaps_2026-12-24`, `hir_accessor_guard_stops_in_optional_place_2026-12-24`, etc.), Post-P4 closure sweep (`38+` `verification_pending` bugs), and open TODOs `todo:725`, `todo:1216`, `todo:782`, `todo:1293`, `todo:1294`, `todo:1299`. |

---

## Post-P4 Verification & Closure Sweep Checklist

Once `wt-rel100-bootstrap` finishes `P3b -> P4a -> P4b + Stage 5` and `sh scripts/check/check-slim-core-acceptance.shs` passes, run this ordered verification & closure sweep using the freshly built `phase3-b/simple` / `phase4/bin/simple` binaries and the rebuilt `release/1.0.0` Rust seed:

### 1. Remaining P0 & Stage 4 Bootstrap Gate Bugs
- [ ] **`native_parameter_struct_fields_all_read_at_offset_zero_2026-12-24`** (P0, `verification_pending`, `#20991`): Verify with rebuilt P3b/P4 native compiler that struct parameter fields load at true offsets (`std.common.sdn.parser.parse` accepts lists `[1]`, `[1, 2]` and inline maps) and close.
- [ ] **`seed_llvm_imported_return_type_lost_2026-12-25`** (P0, `open`): Verify with rebuilt `release/1.0.0` Rust seed (`--features llvm`) that imported `f64`/`f32`/`u64` return types and unsigned division/comparison compute accurately and close.
- [ ] **`stage4_debug_cli_native_build_objectless_module_name_segv_2026-12-22`** (P1, `in_progress`): Confirm P4a debug CLI `native-build` completes without exit 139 on objectless modules (`lib.common.render_scene.engine_types`) and close.
- [ ] **`isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12`** (P0, `verification_pending`): Re-verify repeated multi-order runs under rebuilt P4 runtime and close if green.

### 2. Compiler, Native Codegen, Backend & Stdlib `verification_pending` Queue (37 Bugs)
Re-run reproducer + prevention specs on the fresh P3b/P4 self-hosted compiler (or platform-specific lane where noted) and close each verified row:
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
- [ ] `text_accum_release_walk_grows_cfg_2026-12-24` (`#21109`)
- [ ] `typecheck_scope_leaves_freed_unit_queues_2026-12-24` (`#21109`)
- [ ] `if_val_on_plain_value_is_only_warned_2026-12-24` (`#21134`)
- [ ] `list_count_with_a_value_gives_the_length_2026-12-26` (`#21138`)
- [ ] `interpreter_ignores_user_eq_method_2026-12-24` (`#21138`)
- [ ] `change_to_a_temporary_is_lost_without_message_2026-12-26` (`#21138`)
- [ ] `private_function_of_unimported_name_callable_2026-12-24` (`#21153`)
- [ ] `directx_resident_report_cannot_qualify_2026-12-25` (`#21155` — Windows/DirectX lane qualification required; cannot verify on Linux host)
- [ ] `native_file_worker_refuses_mcdc_streaming_2026-12-24` (`#21166`)
- [ ] `native_named_spec_import_misses_matcher_trait_2026-12-24` (`#21166`)
- [ ] `mir_default_pad_miss_emits_short_call_silently_2026-12-23` (`#21181`)
- [ ] `native_split_impl_sibling_method_unresolved_2026-12-24` (`#21181`)
- [ ] `native_build_reverse_reference_facts_freed_with_typecheck_scope_2026-12-24` (P1, fixed in source)
- [ ] `ftp_client_step_blocks_in_connect_and_lookup_2026-12-24` (P1, `verification_pending`)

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

---

## Final Linux `x86_64` Phase 4 + Stage 5 + Acceptance + Internal-Linker Completion Ledger (2026-12-29)

- **Baseline Commit:** `e0b8367e96ba78d6f98416620f4db4c2d612f397` (`release/1.0.0`)
- **Build Mode:** Strictly canonical **`--compile-mode=file` (`file -> obj`)** via `simple_build_runner`, **WITHOUT `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`** (default checkpoint interval `= 16`), bounded RAM (`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=120000000`, `--threads=8`).
- **Final Verdict:** **`P3b -> P4a -> P4b -> P4b-selfhost (simple-ilg) -> 9/9 Stage 5 Essentials -> check-slim-core-acceptance.shs -> P4b:internal-linker-gate (SIMPLE_LINKER=internal)` ALL 100% PASS.**

### Complete Verified Artifact Digest Ledger (`p4-from-p3b`)

| Stage / Artifact | Size (bytes) | SHA-256 | Gate Verdict |
|---|---:|---|---|
| **P4a** `bin/simple-debug` | `114,781,744` | `39d35631a6334059c68cd28314a25c418d5d27da346c01d123d975e3c702f561` | **PASS** (`G-P4A-DYN-SPY-SANITY` PASS) |
| **P4b** `bin/simple` (release) | `54,234,432` | `0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1` | **PASS** (core smoke 8/8, Cranelift RSS, cold HIR PASS) |
| **P4b -> P4b** `bin/simple-ilg` (with PR `#22072`) | `34,350,624` | `84dcad547913e9c8e42a783c8cd4d34b6fae52234698abe77bc48d3416ab5444` | **PASS** (prod stripped self-hosted CLI) |
| **Internal Linker Gate** `internal-linker/simple` (`SIMPLE_LINKER=internal`) | `102,453,568` | `ff1110befa9fffff5c466369d99cfdb69d26cb6f4df5ae7d23d916132a838969` | **PASS** (`[linker] engine=internal:elf`, `--version` -> `Simple v1.0.0-rc.1`) |
| **Internal Linker Hello (default)** `internal-linker/hello/hello` | `26,280` | `b10a79dd702a0ac0ec6a090bf01b945fbeec037121d4522695fb596198828481` | **PASS** (`hello`, exit 0) |
| **Internal Linker Hello (`SIMPLE_LINKER=internal`)** `internal-linker/hello-internal/hello` | `65,456` | `22caa946aed67af5fbe4d5f09536f063d196b76bb39898782203bc8f0c356b30` | **PASS** (`[linker] engine=internal:elf`, `hello`, exit 0) |
| **Stage 5 #1** `essentials/simple_test_runner` | `16,766,496` | `d413e20d6ba440192ee67a14be9a5a716490f82db548a57ccea292b91f77861d` | **PASS** |
| **Stage 5 #2** `essentials/simple_build_runner` | `3,134,808` | `747e274e3685850378e9c7c096ca0363169f2b0496e0d4066f486efa22d30d89` | **PASS** |
| **Stage 5 #3** `essentials/simple_mcp_server` | `2,763,120` | `c0028c2ad89fb7e9b1f06c758d04637a5a15c553e58622ab5d38e1edcd1cc11e` | **PASS** (`check-mcp-lsp-endurance.shs` PASS) |
| **Stage 5 #4** `essentials/simple_lsp_mcp_server` | `1,110,640` | `7c296a8c81c820c32969c4cb84784bc1abeea6607407ddc279885e69ed1c13f3` | **PASS** (`check-mcp-lsp-endurance.shs` PASS) |
| **Stage 5 #5** `essentials/simple_provider` | `121,648` | `d352050f81a82e2c5e612bdb7b1fa6a25041a06a77516ae0539261a4d31801a6` | **PASS** |
| **Stage 5 #6** `essentials/simple_build_progress` | `170,136` | `de8772b0be52c4652749325af59cae8f807397f15860aa0a226cc1a6b8e3cf78` | **PASS** |
| **Stage 5 #7** `essentials/simple_dynsmf_status` | `295,928` | `c7fa6745fefe9b4db49708282f15189fa64ee37c296b86bc7eb3af3d772ece4f` | **PASS** |
| **Stage 5 #8** `essentials/simple_lint` | `8,254,312` | `4e182b1e9b625598cb3e4af2c226fa0100841462d25ae57e1712118afa0eee24` | **PASS** |
| **Stage 5 #9** `essentials/simple_smf_run` | `1,305,384` | `27efa9956f8d89dc5f3533bbf92ba7e7711cabc2f48df5ebfe6ff2f2ac75d94a` | **PASS** (`check-smf-image-native.shs` 22/22 PASS on unstripped dev build `5d983d9a...`) |
| **Slim-Core Acceptance** `scripts/check/check-slim-core-acceptance.shs` | — | — | **PASS** (`rc=0`) |

#### 18/18 Backend Dynlibs (`bin/lib/libbackend_*-x86_64-unknown-linux-gnu-v1{,-debug}.so`) — ALL PASS

| Backend | Debug `.so` (bytes / SHA-256) | Release `.so` (bytes / SHA-256) |
|---|---|---|
| `c` | `42,095,528` / `b7022abd240ed591156b093ce0b419dd6648c90dc01020f0801df680f74f82e6` | `21,798,856` / `ae373fad5750a36dd66ba02b55b1344eb10ae5b2fd63e6e3de8fd8345eb6d8d9` |
| `cuda` | `42,228,264` / `a15f45fba5a142682b59a0cd8ef73e94731c2bb2ec9cc0c7b5d8c577369133d3` | `21,839,832` / `39e94d3bba2593cdf53fc790017ad366411f6c9e9ba0aff0d301708e8c73a59c` |
| `hip` | `41,817,960` / `c743324359d221f7457c88aa635381257417107e04c1d46b02962d033674592b` | `21,638,472` / `e474d5a26212240d5dc4f0b3a76fcac457977fa819a075386a8c8b8f06e52bdc` |
| `lean` | `43,839,976` / `18a0dccb131a449222b158f753b6cbac147b8c5d59a1ad328363609485f5814c` | `22,747,160` / `c9d62e830e87644153dc51ec3a9237cbc22bf5a2444bdfb32a0f1a7489ccd2c8` |
| `lua` | `41,525,328` / `4f5183b1041f35b5ce3307dc4b1d876f90aad527d47257ec214b5d0f9d8e7129` | `21,467,488` / `bda8ab857dbe1d5be14f9231a33a1981161f92299f9709433dc1c7ace87469cc` |
| `opencl` | `42,113,776` / `284df3b338f536e308ed5f1e19ec0f23c816b6a9247e102dc5248677637bd23f` | `21,784,232` / `94c8bb160832559c7469542d02e0246f269bed8df2b28287cf7877712daaf5bc` |
| `vhdl` | `119,668,072` / `170aa894dbc9c4046b40293cfd6d1b93622cdf7803d945b17471aa6de21baacc` | `63,230,968` / `aa30dcbdc581ea111b86eab13247ead228d05cef90e0e5841cf6024f098e8bd8` |
| `vulkan` | `42,043,824` / `23dd08b6481a8c93fc0f4dfd893b598824de5ad9bf681d633ab2f4a97c76e835` | `21,726,896` / `5872e268f47707c5baf7adb92c9d58db3dfea25f7f94f1ee308f23aa1eb7683b` |
| `wasm` | `87,238,632` / `f8b2a362eae1feaacb590cb4032ea36bd3bb30dea5cfa1bf99b2c3dc8185ce61` | `45,904,448` / `b1bdc01cfbbb69a21da7da83b849fc7dfc0c13e49e36c8ccb8259d707bd59927` |

### Final Wave PRs Merged on `release/1.0.0` (2026-12-28 .. 2026-12-29, 230+ Total Carbon PRs)

- **Stage 4/5 & Internal-Linker Compiler/Stdlib Unblockers:** `#21918` (`three_payload_semantic_closure.spl` `Ok(refs)`), `#21920` (`json_deep_clone` optional guard), `#21934` (`saml/parser.spl` `if val` unwraps), `#21990` (`hir_declaration_decoder_v1.spl` `hc_dec_visibility`/`hc_dec_symbol_kind` unwraps), `#22072` (`internal:elf` bracketed `--as-needed -l` groups + `-l:` prefix + `ElfLinkRequest.optional_shared_paths`, unblocking `P4b:internal-linker-gate` on Linux), `#22195` (`driver_hir_pipeline_passes.spl` / `driver_hir_pipeline_lowering.spl` `resolve_methods_module_owner ??` unwraps).
- **Parallel P1/P2 Code Fixes:** `#22038` (last open P1 `native_field_of_untyped_object_reads_slot_zero_2026-12-23`, Decision 50 fatal `E-FIELD-UNKNOWN-RECEIVER` + 4 real call-site fixes), `#22041` (TODO `#767` `coff_collect_directives` stray `@when` removal -> `48/48 PASS` + `spec.spl` native dict eq & empty-value truthiness `26/26`), `#22064` + upstream `ormastes/simple-os#671` (20 remaining Python hex format specs in SimpleOS), `#22067` (3 Rust seed interpreter P2s: `mkdirat`/`rt_file_lock`, widened `u8` shift, bool array index), `#22076` (`schema_type_binding` warning tolerance specs + `[E-RESULT-OPTIONAL-CHAIN]` for `?.` on `Result`), `#22096` (3 Rust seed interpreter P2s: int-to-float assign, guarded optional store, captured optional `is_some`), `#22116` (2 MIR P2s: `panic()` as trait result + `??` narrowing optional int default).
- **Verified Tracking v2 Closure Batches:** `#21923` (V38), `#21925` (T5: TODOs `#448`, `#1269`), `#21926` (V39), `#21927` (T6: TODO `#905`), `#21931` (T7: TODO `#913`), `#21947` (T8: TODO `#790`), `#21962` (V40: 3 P1 SMF + 1 P1 SCV bugs), `#22050` (V41: 4 P1 `vp` bugs), `#22074` (V42: 4 P2 bugs + V42 sync for `#22038`/`#767`/`spec.spl`), `#22080` (V43: 2 P2 bugs), `#22119` (V45: 2 P2 MIR bugs), `#22098` (V44: 3 P2 seed interpreter bugs).

### Live Stage 4b Verification Evidence Summary
- `scripts/check/check-smf-image-native.shs` (`P4b` + unstripped dev `simple_smf_run` `5d983d9a...`): **22/22 PASS** (14 native SMF programs + `1532/1532` host symbol table).
- `scripts/check/check-mcp-lsp-endurance.shs` (Stage-5 `simple_mcp_server` + `simple_lsp_mcp_server`): **PASS** (`endurance_status=pass`, 5/5 sessions each, 100 requests, 0 errors, 0 orphans, `mcp_req_p95_ms=20` / `5960 KiB`, `lsp_req_p95_ms=10` / `3948 KiB`).
- `P4b check src/compiler`: **PASS** (`rc=0`, 0 `E-RETURN-TYPE`, 0 `any-escape`, 0 `enum-contract`).
- Native OS Crypto KAT (`20/20 PASS`), SSH AES-256-GCM SFFI v2 (`4/4 PASS`), Linux signed memfd SFFI provider `.so` E2E (`3/3 PASS`), `scripts/check/check-native-aggregate-empty-option.shs` (`PASS`).

### Final Repo-Wide Tracking Counts at `e0b8367e96` & Honest Non-Closure Inventory
- **Bugs (`4,648` total):** **`4,160` closed**, **`0` open P0**, **`0` open P1**, `488` non-closed across all OS/HW/QEMU/frozen repos (`252` open: `124` P2, `127` P3, `1` P4; `230` `verification_pending`: `3` P0, `53` P1, `118` P2, `56` P3; `6` blocked: `3` P2, `3` P3).
- **TODOs (`1,332` total):** **`918` closed**, `414` non-closed across all OS/HW/QEMU/frozen repos (`274` open, `131` `verification_pending`, `9` blocked).
- **Honest Non-Closures (NOT fabricated):**
  1. **Missing host QEMU/OVMF:** Neither `qemu-system-{x86_64,riscv64,aarch64}` nor `/usr/share/OVMF` is installed on this host, so all SimpleOS/FreeBSD QEMU boot items remain honestly open/`verification_pending`.
  2. **Physical hardware & external OSes:** Baremetal physical board (`P0 isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12`), macOS/Darwin (`P0 stage3_macos_full_graph_hir_sigsegv_2026_09_21`), Windows/MSVC/DirectX, FreeBSD, and `aarch64` 63 GiB / 122 GiB items remain open for their respective hosts/runners.
  3. **Real live residuals confirmed on `P4b`:** `native_mut_parameter_replacement_lost_2026-12-24` (Decision 44: class/text/number `mut` param replacement still fails live on `P4b`), `native_spec_matcher_aggregate_equality_and_truthiness_2026-12-24` (compiler-owned erased struct/tuple `any`-boxing residual), `full_cli_phase3_root_process_exceeds_50g_during_hir_readoption_2026-11-22` (requires 7,005-module FullCLI `MemoryMax=50G` run), `stage3_closure_loop_rss_growth_after_provider_feed_2026_10_20` (requires `THREADS=1` `SIMPLE_MIR_SECTION_PROFILE_FILE` slope run), TODO `#767` (Linux `P4b` `48/48 PASS` recorded; FullCLI/Windows producer `#763` still open), TODO `#1513` (`cso_03_tui_geometry_dialogs_mouse_spec.spl` >6 GiB RSS), `web_showcase_vector_font_evidence_style_budget_truncation_2026-08-01` (missing runtime HTTP job APIs + owner policy decision).
  4. **Frozen standalone repos (`config/check/frozen_migrated_sources.sdn`):** Items owned by `ormastes/simple-os`, `ormastes/simple-caret-suite`, `ormastes/simple-ide`, and `ormastes/simple-browser` must land upstream first.
