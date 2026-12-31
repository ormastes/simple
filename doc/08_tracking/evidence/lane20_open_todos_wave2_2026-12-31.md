# Lane 20 — Open Pure-Simple TODO Drain Wave 2 Evidence (`2026-12-31`)

- **Branch:** `work/rel100-lane20-open-todos-wave2` (base: `origin/release/1.0.0` @ `ace238202beab2aea5fd06b1f641ae64d6bfda3a`)
- **Host:** `linux_x86_64` (`x86_64-unknown-linux-gnu`)
- **Admitted Pure-Simple Stage-2 Compiler (`$S2`):** `/home/yoon/dev/wt-rel100-bug-drain/build/stage2_450cc201_backup/simple`
  - **`S2_SOURCE_SHA`:** `450cc20116537d07f5683d6488f7f8ab20a372ca`
  - **`S2_SHA256`:** `0ba51e2803ca0d654b31082a58c9676cb98aa53b1ef736ba6bec8502e89ec783` (verified live via `sha256sum`)
  - **`PROVENANCE`:** `pure-simple` (`stage2-provenance: pure-simple`, `stage2-sanity: pass`, K1 LLVM + Cranelift)
- **Authority Rust Bootstrap Seed (`$SEED`, test harness host only):** `/home/yoon/dev/wt-rel100-bug-drain/build/seed_target/bootstrap/simple`
  - **`SEED_SHA256`:** `f5c6e1a64c451055a148867f505c8d9f1b528d9b01f8c3822ca9d476e9f90cc1` (verified live via `sha256sum`)

---

## Summary (7 Assigned Open Pure-Simple TODOs)

| TODO | Prio | Transition | Summary Verdict |
|------|------|------------|-----------------|
| `#1461` | P2 | `open -> closed` (`completed`) | Verified live on admitted Stage-2 `$S2` (`stage=stage2, execution=interpreter`): same-name imported static providers (`11,22`), `mut_param_copyout` **62/62 PASS** (`414,040 KiB`, `14.56s`), `index_store_owned` (`249,956 KiB`, `3.33s`), full 10-case `walker_slice4` (`249,704 KiB`, `3.80s`), BG4 `std.spec` `to_contain` **1/1 PASS** (`2,824,348 KiB` ~2.69 GiB << 6 GB, `132.02s`), plus 26/26 seed backend specs PASS. Coordinator may close linked bug `interp_frontend_gap_chain_2026-12-14` from this evidence. |
| `#1469` | P2 | `open -> closed` (`completed`) | Verified live on admitted Stage-2 `$S2` (`stage=stage2, execution=interpreter`): cross-provider returned enum ownership (`7,42`, decoy `99` ignored), constant-folded discriminants (`12,13,45`), positional `rt_enum_payload` + `rt_tuple_get` (`49,49,21,7`), wrapper owners (`Some/None/Ok/Err`), duplicate discriminant rejection (`EE-01`), `mut_param_copyout` **62/62 PASS** on `$S2`, 113-module surface/HIR phase profile (`surface=6.43s`, total `132.02s` < 150s), plus 26/26 seed enum specs PASS. Linked bug `stage2_run_lane_unbound_rt_enum_discriminant_2026-12-15` already closed. |
| `#883` | P2 | `open -> verification_pending` | Verified `#14154` natively on admitted Stage-2 `$S2`: LLVM `len=808000 cond=12000 alias=true` (`rc=0`, **Peak RSS `5,060 KiB` ~4.94 MiB << 50 MB**, `0.99s`) and Cranelift (`rc=0`, **Peak RSS `4,592 KiB` ~4.48 MiB << 50 MB**, `0.93s`) + `text_accum_release_spec.spl` **15/15 PASS**. Honestly held at `verification_pending` strictly because `todo_scope_selectors` specifies `stage=stage4, execution=native` (P4 binary). |
| `#886` | P2 | `open` (updated) | `optional_interpolation_render_spec` **109/109 PASS**, `if_val_payload_interp_type_spec` **4/4 PASS**, `optional_for_and_generic_class_arg_spec` improved `9/12 -> 10/12` (all 8 `for v in Optional` PASS; 2 fail on `Bx<i64>.put(hit)`). Stage-2 LLVM & Cranelift pass `#14444` interpolation + `for v in opt` + `Bx<i64?>.put(hit)`, but `Bx<i64>.put(hit)` after `if hit != nil:` prints Option heap pointer (`107295572464193`) due to Dec 23 `native_generic_class_field_raw_word_in_generic_code_2026-12-23` tagged-field ABI shift, and `$S2 run` rejects `for v in opt` (`for loop over a non-iterable value`). |
| `#891` | P2 | `open` (updated) | Seed specs: `jit_erased_option_text_form_spec` **5/5 PASS** (seed JIT still emits `Option::Some(12)`/`Option::None`), `f64_option_some_print_sink_spec` **1/3 PASS, 2 FAIL** (`f32?` `0.10000000149011612` on seed). Stage-2 `$S2 run` & `SIMPLE_EXECUTION_MODE=jit $S2 run` emit bare `12`/`nil`, BUT `$S2 native-build --backend llvm` emits **`parsed=96` / `relay=96 nil`** (`12 << 3`, tagged int printed raw through untyped param). Blocked on Stage-4 full CLI deployment + native `parsed=96` fix. |
| `#1602` | P2 | `open` (`reviewed`) | Audited all repo callers of deprecated `std.common.crypto.x509.x509_parse_der`: `src/os/smf/dynsmf_session.spl:128` (`simple-os`, `phase1_frozen` in `config/check/frozen_migrated_sources.sdn`) lists `"x509_parse_der"` in the `crypto` dynSMF bundle exports (`src/lib/common/crypto/dynsmf_entry.spl:32`); `x509_spki_algorithm_spec.spl` (7/7 PASS) and `asym_x509_mldsa_harden_spec.spl` test it; removal is explicitly deferred to the next major version (`2.0.0`). Upgraded `todo_classification` `unreviewed -> reviewed` (`core_lib.crypto`) with honest frozen-OS blocker. |
| `#1` | P3 | `open` (updated) | Drifted source moved in Wave 4Y (`ca9609f3e6`) from `switch_operators_calls.spl:5186` to `src/compiler/50.mir/_MirLoweringExpr/switch_enum_match_flat_v1.spl:1825`. Prerequisite duplicate-enum-name collision resolver still absent (`enum_bare_name_collisions` remains warn-and-overwrite at `module_lowering.spl:1950`, `declaration_providers_v1.spl:1110`); runtime `rt_panic` + `terminate_abort` traps protect both total and partial matches. Updated file/line & blocker. |

---

## 1. Stale Post-Wave-4B / `76b881cb2c` Spec Alignments (3 unit specs, zero compiler/lib source edits)

1. **`test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`** (example 49, `c49_main`):
   - Prior assertion expected `"1"` with note `(non-mut policy; seed differs)`.
   - Wave 4B commit `b435d8a75e` (`interp_nested_fn_push_not_seen_by_caller_2026-12-24`) intentionally updated `call_closure` in `interpreter_calls.spl` to publish mutated array parameters back to the caller.
   - Confirmed live on Stage-2 native LLVM (`probe_c49.bin` -> `c49=9`, exit `0`), Stage-2 `$S2 run` (`9`), and Rust seed (`9`). Updated example 49 oracle to `"9"` -> **62/62 PASS** on `SIMPLE_BIN="$S2"`.
2. **`test/01_unit/compiler/backend/interpreter_option_equality_spec.spl`** (line 21):
   - Commit `76b881cb2c` (`absent_option_equals_nil_differs_per_lane_2026-12-24`, verified by `interp_absent_option_eq_nil_spec.spl`) intentionally made `eval_binop(Eq, Value.Option(None), Value.Nil)` return `true` while keeping `values_equal(Value.Option(None), Value.Nil)` strict (`false`). Updated example 1 to assert both -> **3/3 PASS**.
3. **`test/01_unit/compiler/backend/interpreter_enum_named_payload_spec.spl`** (line 23):
   - Wave 4B (`b435d8a75e`, `interpreter_any_integer_in_optional_float_place_stays_integer_2026-12-26`) tightened `interp_check_scalar_place_v1` so declared `i64` parameters reject `Value.Tuple`. Updated test helper `fn score(pair: i64)` -> `fn score(pair)` to accept the guest tuple returned by `rt_enum_payload` -> **4/4 PASS**.

---

## 2. Detailed Verification Receipts

### 2.1 TODO `#1461` (`closed`, `completed`)
- **Stage-2 `mut_param_copyout` (`62/62 PASS`, `414,040 KiB` ~404 MiB, `14.56s`, exit `0`):**
  ```bash
  /usr/bin/time -v env SIMPLE_BIN="$S2" SIMPLE_LIB=src "$SEED" test test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl --mode=interpreter
  # SPEC FILE VERDICT: ... outcome=OK declared>=62 executed=62 passed=62 failed=0 skipped=0
  # Elapsed: 0:14.56 | Maximum resident set size (kbytes): 414040 | Exit status: 0
  ```
- **Stage-2 same-name imported static providers + Option equality + `index_store_owned` (`probe_1461_1469.spl`, `249,956 KiB` ~244 MiB, `3.33s`, exit `0`):**
  ```bash
  /usr/bin/time -v env SIMPLE_LIB=src "$S2" run build/l20_probes/probe_1461_1469.spl
  # iso=11301109,1050550,3401,1234423407
  # ws4=47,33,19
  # static=11,22 enum_disc=7,42 pair=49 opt_eq=true decoy=99
  # ALL_1461_1469_PASS
  # Elapsed: 0:03.33 | Maximum resident set size (kbytes): 249956 | Exit status: 0
  ```
- **Stage-2 full 10-case `walker_slice4` (`probe_ws4_full.spl`, `249,704 KiB` ~244 MiB, `3.80s`, exit `0`):**
  ```bash
  /usr/bin/time -v env SIMPLE_LIB=src "$S2" run build/l20_probes/probe_ws4_full.spl
  # ws4_10=47,33,19,5,1,21,573,19,[SIMPLE_WS4_NAME],42
  # ALL_WS4_10_PASS
  # Elapsed: 0:03.80 | Maximum resident set size (kbytes): 249704 | Exit status: 0
  ```
- **Stage-2 BG4 `std.spec` `Expectation.to_contain` (`probe_1461_bg4_spec.spl`, 113 modules, `2,824,348 KiB` ~2.69 GiB << 6 GB, `132.02s`, exit `0`):**
  ```bash
  timeout 240 /usr/bin/time -v env SIMPLE_LIB=src "$S2" run build/l20_probes/probe_1461_bg4_spec.spl
  # BG4 std.spec to_contain on Stage 2
  #     it checks to_contain without field access on non-struct ... ok
  # SPEC FILE VERDICT: ... outcome=OK declared>=1 executed=1 passed=1 failed=0
  # Elapsed: 2:12.02 | Maximum resident set size (kbytes): 2824348 | Exit status: 0
  ```
- **Seed backend unit specs (`26/26 PASS`):**
  - `interpreter_option_equality_spec.spl`: `3/3 PASS`
  - `interpreter_session_ownership_abi_spec.spl`: `3/3 PASS`
  - `interpreter_imported_static_unresolved_spec.spl`: `6/6 PASS`
  - `interpreter_backend_index_store_owned_spec.spl`: `4/4 PASS`
  - `interpreter_backend_walker_slice4_spec.spl`: `10/10 PASS`

### 2.2 TODO `#1469` (`closed`, `completed`)
- **Stage-2 returned enum ownership across colliding providers (`probe_1461_1469.spl`):** `enum_disc=7,42 pair=49 decoy=99`, `ALL_1461_1469_PASS` (`rc=0`, `3.33s`, `249,956 KiB`).
- **Stage-2 constant-folded discriminants + positional `rt_enum_payload` + `rt_tuple_get` + ordered/reordered named payloads (`probe_1469_payload.spl`):** `fold=12,13,45 payload=49,49,21,7`, `ALL_1469_PAYLOAD_PASS` (`rc=0`, `135 ms`).
- **Stage-2 wrapper owners (`CustomWrap.{Some,None,Ok,Err}` vs stdlib `Option`) + named/positional payloads (`probe_1469_extra.spl`):** `wrap=0,1,2,3 vals=10,20,5 named=49,49,21`, `ALL_1469_EXTRA_PASS` (`rc=0`).
- **Stage-2 full duplicate enum discriminant rejection (`probe_1469_dup_neg.spl`):** `Interpret error: EE-01: duplicate enum discriminant` (`rc=1`, expected rejection).
- **Stage-2 `mut_param_copyout` (`62/62 PASS`, `414,040 KiB`, `14.56s`, `rc=0`)** — see §2.1.
- **Stage-2 113-module `std.spec` import & module surface profile (`probe_1461_bg4_spec.spl`):**
  - `source_closure`: `1.78s` (`113` files), `load_sources`: `0.35s` (`237` entries), `parse`: `10.91s`
  - Module surface construction: `surface_build=2.34s`, `surface_alias=0.05s`, `surface_freeze=4.05s` (**`6.43s` total** — not the bottleneck)
  - `hir` lowering (113 modules): `73.14s`; post-HIR passes (`any-escape` + `enum-contract` + finalization): `32.64s`; runtime execution: `~5.5s`; total wall `132.02s` (< 150s), Peak RSS `2.69 GiB`.
- **Seed enum unit specs (`26/26 PASS`):**
  - `interpreter_enum_discriminant_spec.spl`: `14/14 PASS`
  - `interpreter_enum_duplicate_discriminant_spec.spl`: `4/4 PASS`
  - `interpreter_enum_named_payload_spec.spl`: `4/4 PASS`
  - `interpreter_enum_wrapper_owner_spec.spl`: `4/4 PASS`

### 2.3 TODO `#883` (`open -> verification_pending`)
- **Seed unit spec:** `test/01_unit/compiler/mir/text_accum_release_spec.spl` -> **15/15 PASS** (`exit 0`).
- **Admitted Stage-2 LLVM native:**
  ```bash
  SIMPLE_LIB=src SIMPLE_BINARY="$S2" SIMPLE_NATIVE_COMPILER="$S2" \
    "$S2" native-build --backend llvm --source test/fixtures/compiler \
    --entry test/fixtures/compiler/text_accum_release_native.spl -o build/l20_probes/text_accum_release_native.bin
  /usr/bin/time -v ./build/l20_probes/text_accum_release_native.bin
  # len=808000 cond=12000 alias=true
  # Elapsed: 0:00.99 | Maximum resident set size (kbytes): 5060 (~4.94 MiB << 50 MB) | Exit status: 0
  ```
- **Admitted Stage-2 Cranelift native:**
  ```bash
  SIMPLE_LIB=src SIMPLE_BINARY="$S2" SIMPLE_NATIVE_COMPILER="$S2" \
    "$S2" native-build --backend cranelift --source test/fixtures/compiler \
    --entry test/fixtures/compiler/text_accum_release_native.spl -o build/l20_probes/text_accum_release_native_cranelift.bin
  /usr/bin/time -v ./build/l20_probes/text_accum_release_native_cranelift.bin
  # len=808000 cond=12000 alias=true
  # Elapsed: 0:00.93 | Maximum resident set size (kbytes): 4592 (~4.48 MiB << 50 MB) | Exit status: 0
  ```
- **Hold Reason:** `todo_scope_selectors` specifies `stage=stage4, execution=native` (`text_accum_release_p4_native_rss`). Advanced to `verification_pending` with blocker `blk_883_stage4_p4_native_rss`.

### 2.4 TODO `#886` (honestly kept `open`)
- **Seed MIR specs:** `optional_interpolation_render_spec.spl` **109/109 PASS**; `if_val_payload_interp_type_spec.spl` **4/4 PASS**; `optional_for_and_generic_class_arg_spec.spl` **10/12 PASS, 2 FAIL** (`Bx<i64>.put(hit) after a nil check passes the raw payload word` and `a Bx<i64?> parameter receiver gets the handle; a Bx<i64> one keeps the word`, both `expected 1 to equal 0` for `presence_handle_some`).
- **Stage-2 native probe (`probe_886.spl`, `--backend llvm` & `--backend cranelift`):**
  - PASS: `interp_bare=3,nil,hi,nil,true,nil,2.5,nil`, `interp_dbg=Option::Some(3),Option::None,Option::Some(hi),Option::None`, `dict_get=3,nil,pv=3`, `for_opt=30,102,7,3,4,3,2`, `bx_opt=3,-1,Option::Some(3),Option::None`.
  - FAIL: `bx_raw=99758262853649` (LLVM) / `102907626450961` (Cranelift); isolated `probe_886_bx.bin` printed `bx_raw_alone=107295572464193` vs `bx_raw_ifval=3`. Root cause: `src/compiler/50.mir/_MirLoweringExpr/expr_call_return_v1.spl:680-684` (`native_generic_class_field_raw_word_in_generic_code_2026-12-23`) changed generic-class bare-`T` fields to tagged words (`is_class_erased_container_owner_v1(Bx) == false`), so `b.put(hit)` routes through `box_runtime_value(hit)` -> `presence_optional_value_handle(hit)`, boxing an Option handle into a `Bx<i64>` slot.
- **Stage-2 interpreter (`$S2 run probe_886.spl`):** passes `#14444` interpolation, then fails at `for v in x:` with `Interpret error: for loop over a non-iterable value`.

### 2.5 TODO `#891` (honestly kept `open`)
- **Seed specs (`SIMPLE_BIN="$SEED"`):** `jit_erased_option_text_form_spec.spl` **5/5 PASS**; `f64_option_some_print_sink_spec.spl` **1/3 PASS, 2 FAIL** (`f32? = Some(0.1)` emitted `Option::Some(0.10000000149011612)`).
- **Stage-2 `$S2` on `test/fixtures/jit_differential/erased_option_text_form.spl`:**
  - `$S2 run` (`rc=0`) and `SIMPLE_EXECUTION_MODE=jit $S2 run` (`rc=0`): `parsed=12`, `parsed_none=nil`, `explicit=12`, `explicit_none=nil`, `relay=12 nil` (matches 2026-12-05 bare/`nil` rule).
  - `$S2 native-build --backend llvm` (`rc=0`): **`parsed=96`**, `parsed_none=nil`, `explicit=12`, `explicit_none=nil`, **`relay=96 nil`** (native bug: `12 << 3 = 96` tagged int word printed raw through untyped param).
- **Hold Reason:** Seed JIT still prints `Option::Some(12)` (Rust seed frozen), Stage-4 self-hosted full CLI not deployed, and Stage-2 LLVM native still prints `96` for `"12".parse_int()` through untyped params.

### 2.6 TODO `#1602` (honestly kept `open`, classified `reviewed`)
- **Caller & freeze audit (`git grep`):**
  - `src/os/smf/dynsmf_session.spl:128` (`simple-os`, **`phase1_frozen`** in `config/check/frozen_migrated_sources.sdn`) lists `"x509_parse_der"` in the `crypto` dynSMF bundle exports (`source_module: "std.common.crypto.dynsmf_entry"`).
  - `src/lib/common/crypto/dynsmf_entry.spl:32` re-exports `std.common.crypto.x509.{x509_parse_der, x509_parse_spki}`.
  - `src/lib/common/crypto/x509.spl:320` already carries `@deprecated("Use x509_parse_der of std.cert.x509_typed instead")`; TODO text explicitly defers removal `"with the next major version"`.
  - Live crypto specs: `test/01_unit/lib/common/crypto/x509_spki_algorithm_spec.spl` **7/7 PASS**, `test/01_unit/lib/common/crypto/x509_der_parse_result_collision_regression_spec.spl` **2/2 PASS**; `test/01_unit/lib/common/crypto/asym_x509_mldsa_harden_spec.spl` also tests `std.common.crypto.x509.x509_parse_der` hardening.

### 2.7 TODO `#1` (honestly kept `open`, file/line updated)
- Wave 4Y (`ca9609f3e6`) moved the TODO from `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:5186` to `src/compiler/50.mir/_MirLoweringExpr/switch_enum_match_flat_v1.spl:1825-1844`.
- `enum_bare_name_collisions` remains a warn-and-overwrite registry (`module_lowering.spl:1950`, `declaration_providers_v1.spl:1110`); promoting `self.error` to `self.error_fatal` remains blocked on a duplicate-enum-name collision resolver, while runtime `rt_panic` + `terminate_abort` traps protect both total and partial matches.
