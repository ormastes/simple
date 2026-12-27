# Wave 1E-TODO Linux Open & Verification-Pending TODO Sweep (2026-12-27)

- **Lane:** `wave1e-todo-verify`
- **Host:** `linux_x86_64` (32 cores, 61 GiB RAM)
- **Target branch / base SHA:** `origin/release/1.0.0` (`9d9eb31abbd711fd2a6428c8a1218959df4863e4`)
- **Fresh Rust seed binary:** `fresh-seed-bin/simple` (`build-commit: 2c9c2d0878dfbc6e253c56abc29f2ccd26b96300`, SHA-256 `b6b1044737eed7ed19ba3b43a1b79b19e5126bea945f14e6a035ba6d7dfbe593`)
- **Admitted Stage-2 pure-Simple bootstrap binary:** `rc-1.0.0-rc.86` (`simple-bootstrap-1.0.0-rc.86-linux-x86_64/bin/simple-runtime`, `PHASE=1`, `BUILD_VARIANT=release`, source commit `4c7b648b53d18a2c19e631a76b28204191ebf08c`, SHA-256 `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`)
- **Build mode policy:** Strictly `file -> obj` (`SIMPLE_FILE_WORKERS=1`) and direct spec execution; zero phased HIR/MIR/OBJ builds used.
- **Disjointness compliance:** Zero edits to `src/**`, `doc/08_tracking/bug/**`, or `phase1_frozen` paths.

## Inventory Summary

- **Total `open` + `verification_pending` TODOs audited:** `328` (`open`: `227`, `verification_pending`: `101`)
- **Bug-shard cross-reference:** Cross-referenced all `4,645` shards in `doc/08_tracking/bug/db/*.sdn` (`bugs` and `bugs_active` tables) against all `328` `open` + `verification_pending` TODOs:
  - Found `29` `open`/`verification_pending` TODOs referencing any `closed`/`fixed` bug shard.
  - Cross-referenced all `305` bug shards modified since Wave 1B (`959e2cf6a3..9d9eb31abb`) that are now `closed`/`fixed`: `0` additional open/VP TODOs reference them.
- **Closed in Wave 1E-TODO (genuinely verified live on `9d9eb31abb`):** `4`
  - **`#1229`** (`verification_pending` -> `closed`, P2, compiler)
  - **`#1233`** (`verification_pending` -> `closed`, P2, compiler)
  - **`#1340`** (`open` -> `closed`, P3, browser)
  - **`#1587`** (`open` -> `closed`, P3, compiler)
- **Remaining after Wave 1E-TODO:** `open`: `225`, `verification_pending`: `99` (`324` total)

---

## Closed TODOs (4)

### 1. TODO `#1229` (P2, compiler, `verification_pending` -> `closed`)

- **Linked bug:** `doc/08_tracking/bug/db/backend_interp_me_struct_receiver_no_copy_back_2026-12-13.sdn` — already `closed` (PR `#16681`, `915f1d281274`, ancestral to `rc.86`; closed under the 2026-12-14 Fable ruling on Stage-2 direct specs, with the 532-module frontend-in-interpreter walker spec routed separately to `interp_frontend_gap_chain_2026-12-14` / TODO `#1461`).
- **Scope:** `primary: stage=stage2, execution=interpreter` (+ `seed_interp: stage=seed, execution=interpreter` for `walker_slice4`).
- **Verified live at `9d9eb31abb`:**
  - `me_receiver_direct` (admitted Stage-2 `rc.86`, `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 env SIMPLE_ASSET_ROOT=<rc86> SIMPLE_LIB=src SIMPLE_BIN=<rc86> <rc86> run test/01_unit/compiler/backend/interpreter_me_receiver_copyback_direct_spec.spl`):
    - **5/5 PASS** (`rc=0`, `62.54s` wall, Max RSS `1,694,616 KiB`).
    - Fresh seed control (`--mode=interpreter --no-session-daemon`): **5/5 PASS** (`223ms`, `rc=0`).
  - `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl` (Stage-2 `rc.86`, `MemoryMax=6G MemorySwapMax=0`):
    - **62/62 PASS** (`rc=0`, `61.72s` wall, Max RSS `1,868,900 KiB`).
  - `walker_slice4` (fresh seed `--mode=interpreter --no-session-daemon`, `test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl`):
    - **10/10 PASS** (`5,803ms`, `rc=0`).
    - Transparent note: `walker_slice4` imports the 532-module compiler frontend (`rc.86 run` reached module `162/532` at `360s` timeout); per the 2026-12-14 Fable ruling on the linked bug shard, that full frontend-in-interpreter lane is tracked separately under `interp_frontend_gap_chain_2026-12-14` (TODO `#1461`, kept `open`).

### 2. TODO `#1233` (P2, compiler, `verification_pending` -> `closed`)

- **Linked bug:** `doc/08_tracking/bug/db/backend_interp_copyout_skips_call_computed_index_2026-12-13.sdn` — already `closed` (PR `#16686`, `d3bd24d21cbf`, ancestral to `rc.86`; closed under the 2026-12-14 Fable ruling on Stage-2 direct specs).
- **Scope:** `primary: stage=stage2, execution=interpreter`.
- **Verified live at `9d9eb31abb`:**
  - `copyout_direct` (admitted Stage-2 `rc.86`, `MemoryMax=6G MemorySwapMax=0`, `test/01_unit/compiler/backend/interpreter_mut_param_copyout_direct_spec.spl`):
    - **2/2 PASS** (`rc=0`, `57.54s` wall, Max RSS `1,584,644 KiB`).
    - Fresh seed control: **2/2 PASS** (`234ms`, `rc=0`).
  - Additional Stage-2 `rc.86` live controls (`MemoryMax=6G MemorySwapMax=0`):
    - `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`: **62/62 PASS** (`rc=0`, `61.72s`, Max RSS `1,868,900 KiB`).
    - `test/01_unit/compiler/backend/interpreter_me_receiver_copyback_direct_spec.spl` (includes `mut copy-out through a call-computed index (direct)`): **5/5 PASS** (`rc=0`, `62.54s`, Max RSS `1,694,616 KiB`).
    - Fresh seed `test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl`: **10/10 PASS** (`5,803ms`, `rc=0`).

### 3. TODO `#1340` (P3, browser, `open` -> `closed`)

- **Linked bug:** `doc/08_tracking/bug/db/html_css_full_goal_fixture_render_credit_2026-11-30.sdn` — already `closed` (`disposition=fixed` in `rel100-noboot-L4`, `doc/08_tracking/evidence/rel100_noboot_2026-12-19_L4.md`); `#1340` had remained `open` only because `rel100-noboot-L4` was disjoint from `todo_db.sdn`.
- **Requirement:** Persist a Draw IR render-oracle verdict per HTML/CSS feature, verify syntax-only fixtures receive no rendered credit, matching render rows increment rendered counts, and traceability gate consumes the evidence.
- **Verified live at `9d9eb31abb` (fresh seed `--mode=interpreter --no-session-daemon` and POSIX shell):**
  - `crit_1340_fixture_contract` (`sh test/01_unit/scripts/html_css_fixture_evidence_contract_test.shs`): **1/1 PASS** (`rc=0`, *"PASS: genuine fixture structure admitted, inert inputs rejected, and per-feature render verdict SDN contract enforced"*).
  - `crit_1340_full_rendering_goal_status` (`test/03_system/check/html_css_full_rendering_goal_status_spec.spl`): **3/3 PASS** (`776ms`, `rc=0`; verifies syntax-only fixtures receive `0` rendered credit, valid `feature_render_verdicts` SDN rows increment `html_tag_rendered_count=1` and `implemented_css_rendered_count=1`, and forged `witness_digest == control_digest` fails closed with `rc=1`).
  - `crit_1340_manifest_traceability` (`test/03_system/check/html_css_rendering_manifest_traceability_spec.spl` + `sh scripts/check/check-html-css-rendering-manifest-traceability.shs`): **4/4 PASS** (`578ms`, `rc=0`) and **PASS — 389 traceability item(s) checked** (`105` HTML tags, `284` implemented CSS properties across `50` manifest cases, `0` missing, `rc=0`).
  - `crit_1340_render_oracle` (`test/01_unit/lib/gc_async_mut/gpu/browser_engine/web_renderable_feature_render_oracle_spec.spl`): **5/5 PASS** (`33,932ms`, `rc=0`); plus `web_renderable_feature_inventory_contract_spec.spl`: **13/13 PASS** (`909ms`, `rc=0`).

### 4. TODO `#1587` (P3, compiler, `open` -> `closed`)

- **Requirement:** Fix `len()` on an array returned by a function with no declared return type on the self-hosted LLVM native lane (previously printed `0` where `1` is expected).
- **Scope:** `primary: stage=stage2, execution=native, backend=llvm`.
- **Verified live at `9d9eb31abb`:**
  - `crit_native_reproducer` (admitted Stage-2 `rc.86`, `SIMPLE_ASSET_ROOT=<rc86> SIMPLE_LIB=src SIMPLE_FILE_WORKERS=1 <rc86> native-build --backend llvm --source src/lib --entry-closure` on the exact reproducer from `doc/08_tracking/bug/native_untyped_return_fn_drops_tail_value_2026-09-13.md` with `mk_untyped()`, `mk_typed() -> [i64]`, and `dbl(21)`):
    - Build: **PASS** (`rc=0`, `1/1` module in `786ms`, `552 MiB`).
    - Run: **PASS** (`rc=0`), exact stdout:
      - `untyped val=[7] len=1`
      - `typed   val=[7] len=1`
      - `dbl=42`
  - Fresh seed interpreter control (`SIMPLE_EXECUTION_MODE=interpreter`): identical stdout (`untyped val=[7] len=1`, `typed   val=[7] len=1`, `dbl=42`, `rc=0`).
  - Fresh seed `test/01_unit/compiler/hir/untyped_tail_return_infer_spec.spl`: **20/20 PASS** (`9,286ms`, `rc=0`).
- **Classification update:** Promoted `todo_classification` confidence from `candidate` to `reviewed`.
- **Disjointness note:** `doc/08_tracking/bug/db/native_untyped_return_fn_drops_tail_value_2026-09-13.sdn` was intentionally left untouched per Wave 1E-TODO disjointness boundaries.

---

## Audited & Honestly Kept Open / Verification-Pending

### 1. Compiler Priority TODOs `#1584`, `#1586`, `#1588` (Kept `open`)

- **`#1584` (P2, compiler — `BUG-NATIVE-RESULT-CHAR-UNWRAP-20261017`):** `rc.86` LLVM `native-build` (`SIMPLE_FILE_WORKERS=1`) of `Result<char, text>` `unwrap()` and `match Ok(m)` builds (`rc=0`) but still prints empty chars (`unwrap=` / `match=`). Fix commit `cb64456489` postdates `rc.86` (`4c7b648b53`). Awaits post-`cb64456489` Stage-2 rebuild.
- **`#1586` (P2, compiler — `native_primitive_to_i64_ufcs_collision_2026-07-24`):** `rc.86` LLVM `native-build` (`SIMPLE_FILE_WORKERS=1`) of `test/03_system/native/primitive_to_i64_collision.spl` exits `RUN_RC=1`, and `test/fixtures/repro/vpclean_r2d/enum_value_own_to_i64.spl` still prints raw pointer address (`101931408867345`).
- **`#1588` (P2, compiler — `option_narrow_trait_field_assign_empty_owner_2026-11-29`):** Tested all 7 fixtures of `test/01_unit/compiler/codegen/option_narrow_trait_field_native_spec.spl` on `rc.86` LLVM (`SIMPLE_FILE_WORKERS=1`):
  - **5/7 PASS:** `var` (`r=7`, `rc=0`), `val` (`r=7`, `rc=0`), `guarded_none` (`r=-1`, `rc=0`), `none_traps` (rejected statically with `E-OPTION-UNGUARDED-ASSIGN`, `BUILD_RC=1`), `call_arg_rejected` (`BUILD_RC=1`).
  - **2/7 FAIL:** `trait_opt` and `trait_opt_call` are now falsely rejected at typecheck with `E-OPTION-UNGUARDED-ASSIGN` (`BUILD_RC=1`). Kept `open` until all 7/7 pass.

### 2. Linux P1 Crypto / Hash / DB / Network / Package / SFFI / Hooks / Performance TODOs (Kept `verification_pending` / `open`)

Fresh `9d9eb31abb` live verification of host/seed controls confirmed passing while required Stage-4 / native-coverage / owner-decision / Windows criteria remain unmet:

- **`#441` (P1, hash, `verification_pending`):** `xxh3_128_published_contract_spec.spl` **3/3 PASS** on fresh seed; blocked on `crit_441_stage4_native_cov` (admitted Stage-4 native branch coverage `>=99%`).
- **`#442` (P1, hash, `verification_pending`):** `gxhash128_spec.spl` **1/1 PASS** on fresh seed; blocked on `crit_442_stage4_native_cov` (admitted Stage-4 native owner branch coverage).
- **`#443` (P1, crypto, `verification_pending`):** `blake3_published_modes_spec.spl` **5/5 PASS** on fresh seed; blocked on `crit_443_stage4_native_cov` (separate common + OS native owner coverage on Stage-4 binary).
- **`#444` (P1, crypto, `verification_pending`):** `curve25519_rfc7748_spec.spl` **10/10 PASS** on fresh seed; awaits `stage4_crypto_docgen_and_coverage` (`stage4-native`, `all_required_routes`).
- **`#445` (P1, crypto, `verification_pending`):** `rsa_pss_checked_sffi_acceptance_spec.spl` **3/3 PASS** on fresh seed; blocked on `crit_445_stage4_full_sig_suite` (admitted Stage-4 CLI full signature suite).
- **`#447` (P1, database, `verification_pending`):** `sqlcipher_messenger_e2e_spec.spl` **11/11 PASS** (`5,185ms`) on fresh seed; blocked on `crit_447_stage4_native` (`native_binary_sqlcipher_open_spec.spl` requires Stage-4 `DEVHUB_NATIVE_BIN` + `sqlcipher` CLI).
- **`#448` (P1, crypto, `verification_pending`):** `sh scripts/audit/aes256-gcm-sffi-authority.shs` still exits `RC=1` (active regression on `aes_gcm.spl` tag accumulator grep) + `blk_f3_448_native_kat_post_sffi_v2`.
- **`#449` (P1, network, `verification_pending`):** `rfc6455_server_owner_spec.spl` **19/19 PASS** on fresh seed; blocked on `crit_449_stage4_runner` (admitted Stage-4 CLI execution).
- **`#782`, `#784`, `#785`, `#786` (P1, package, `verification_pending`):** Fresh seed specs all PASS (`safe_extract_spec` **5/5**, `resolver_graph_spec` **11/11**, `durable_store_spec` **6/6**, `stream_archive_spec` **6/6**); all 4 explicitly blocked on admitted Stage-4 FullCLI (`crit_782_fullcli_live_extraction`, `crit_784_resolver_stage4_replay`, `crit_785_durable_store_stage4_native`, `crit_786_streaming_codecs_stage4`).
- **`#905` (P1, sffi, `verification_pending`):** `sh scripts/audit/ssh-gcm-sffi-v2-authority.shs` **21/21 PASS** (`rc=0`); blocked on `blk_905_stage4_crypto_run` (part (d) Stage-4 native CLI crypto spec run).
- **`#913` (P1, lib, `verification_pending`):** Fresh seed specs all PASS (`sffi_receipt_handle_binding_spec` **7/7**, integration **3/3**, acceptance **2/2**, `sffi_admission_spec` **15/15** = **27/27 PASS**); blocked on `blk_913_signed_provider_so` (sealed signed test provider `.so` native execution on admitted Stage-4 CLI).
- **`#360` (P1, build, `verification_pending`):** `sh scripts/check/check-push-must-pass.shs --self-test` **34/34 PASS** (`rc=0`); blocked on `blk_360_n2_stage4` (N=2 20-sample Stage-4 benchmark).
- **`#1536` (P1, seed, `verification_pending`):** `core_lexer_receiver_capability_source_spec.spl` **4/4 PASS** (`264ms`) on fresh seed; blocked on `blk_1536_stage2_45g_parse_rss` (Stage-2 compiler tests under `MemoryMax=45G`).
- **`#1556` (P2, performance, `open`):** `native_rc_level3_redundancy_spec.spl` **5/5 PASS** (`12,200ms`) on fresh seed, and `native_rc_level3_spec.spl` **1/1 PASS** (`13,373ms`) with `SIMPLE_NATIVE_COMPILER=rc.86` (fixes `62b0d6c81c4`, `ecc087e641b`, `e4267b0144f` are all in `rc.86`); kept `open` because linked bug `native_text_rc3_char_from_code_loop_6x_slower_2026-12-17.sdn` carries `owner_decision` blocker `blk_vpl4_rc3_target` requiring owner-pinned RC=3/RC=0 latency ratio target.
- **`#1560` (P2, bug, `verification_pending`):** Windows-only (`host_os=windows, host_arch=x86_64, target_os=windows, target_arch=x86_32`, `i686-w64-mingw32` cross-link). Untouched on Linux.

### 3. Remaining 26 of 29 Bug-Linked-Closed TODOs & Other Live Re-Checks (Kept `open` / `verification_pending`)

- **`#1232` (P2, compiler, `verification_pending`):** `interpreter_push_value_semantics_spec.spl` **13/13 PASS** on `rc.86` (`63.41s`, `1,589,448 KiB`), but `interpreter_backend_walker_slice1_spec.spl` (required acceptance criterion) imports the 532-module compiler frontend and times out on `rc.86 run`.
- **`#1373` (P2, compiler, `open`):** `pure_hosted_llvm_typed_nullary_closure_simple_core_spec.spl` **4/4 PASS** (`10,253ms`) on fresh seed; `rc.86` LLVM compiled `hosted_simple_core_typed_closure/main.spl` (`1/1`) but link failed (`simple-core runtime archive unavailable` in `rc.86` package), and full Stage-2 matrix + canonical runtime smoke remain unmet.
- **`#1469` (P2, compiler, `open`):** `interpreter_mut_param_copyout_spec.spl` **62/62 PASS** on `rc.86`, but all 4 `interpreter_enum_*_spec.spl` files import the 532-module compiler frontend and timed out at `180s` (modules 55-63/532) on `rc.86 run`, plus 150s full-import profiling remains unmet.
- **`#1472` (P2, compiler, `open`):** `natural_forms_spec.spl` still fails **5/6** (`1` fail) on fresh seed (`244ms`).
- **`#1384` (P2, runtime, `open`):** `simple_core_option_release_local_spec.spl` now passes **8/8** (`394ms`) on fresh seed `b6b10447...`, but linked bug remains `open` and native/non-Linux memory lanes + `seed_option_reset_rss` remain pending.
- **`#1508` (P3, seed, `open`):** `seed_by_value_param_relink_residual_spec.spl` **11/11 PASS** (`225ms`) on fresh seed, but JIT twin `jit_by_value_param_relink_residual_spec.spl` still fails **0/3** (`344ms`).
- **`#1545` (P2, seed, `open`):** `value_struct_put_back_no_copy_jit_spec.spl` **6/6 PASS** (`5,598ms`) on fresh seed, but exit-before-overwrite fix (`exit_edge_copy_fix`, peak memory linear at 64k iterations) remains open.
- **`#1522` (P1, app, `verification_pending`):** Fix `7527fd18f3` postdates `rc.86` (`4c7b648b53`).
- **`#1257` (P1, compiler, `verification_pending`):** Fix `2ee98c0cfa` postdates `rc.86` (`4c7b648b53`).
- **`#1592`, `#1602`, `#408`, `#715` (P2, `open`):** Confirmed still present in source on `9d9eb31abb` (`devhub/messenger/config.spl:734` prefix loopback check, `x509.spl:286` `x509_parse_der`, `driver_hir_forbids_written_any` TODO, `gui_effects_in_development_spec.spl` `# @tag:in-development`).
- **Remaining bug-linked-closed rows kept unchanged due to explicit unfulfilled own-gate / Stage-3/4 / policy / baremetal requirements:** `#1`, `#440`, `#594`, `#754`, `#905`, `#910`, `#911`, `#913`, `#1124`, `#1227`, `#1228`, `#1230`, `#1253`, `#1266`, `#1269`, `#1288`, `#1307`, `#1313`, `#1315`, `#1367`, `#1428`, `#1441`, `#1475`.
