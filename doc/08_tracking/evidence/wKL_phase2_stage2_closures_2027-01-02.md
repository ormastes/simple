# Wave K+L Phase 2 Stage-2 LLVM Verification & Closure Evidence (2027-01-02)

- **Lane:** `rel100-wKL-phase2` (`work/rel100-wKL-phase2-stage2-closures`, base `origin/release/1.0.0` at `69818d0066`)
- **Host Environment:** `linux_x86_64` (32 CPU, 183 GiB RAM)
- **Admitted Stage-2 Pure-Simple LLVM Binary (`S2_WL`):**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wL_out/stage2/x86_64-unknown-linux-gnu/simple`
  - Source SHA: `bc55a4a8031deb44a3deb82c90fa5cf8219ca8ad`
  - Candidate SHA-256 (verified via `sha256sum`): `e22c3cbe25d2aae11e8c1639d913d65d454dcb84371bf51c2cc5d05fa5add227`
  - Admission Identity: `cb450e355a7d378b1c34ad4ab8df9fddcc0eb0c52bcb0575e77579dfbe6754b6`
  - Receipts: `stage2-provenance.receipt` (`pure-simple`), `stage2-sanity.receipt` (`stage2-sanity: pass`), `admission.env` (`status=admitted`)

## Summary Table (12 Bugs Verified Live on `S2_WL`)

| # | Bug ID | Sev | Prior Status | New Status | Verdict / Root Finding |
|---|--------|-----|--------------|------------|------------------------|
| 1 | `struct_param_copied_when_callee_is_imported_2026-12-31` | P1 | `verification_pending` | `verification_pending` | **HELD** — default `file->obj` `native-build` still emits `__simple_m6_clone_*` in `reader` (`500/1000/2000 = 15,930/32,963/76,210 us`, `58,352 kB` Max RSS); `--build-mode=phased` permanently disabled |
| 2 | `native_struct_refill_exit_frees_add_blocks_2026-12-31` | P2 | `verification_pending` | **`closed`** | **CLOSED (`allowed_common_global`)** — `FLAT_PREV_SOURCE` (`big20_r5`, early returns, returned local/holder, mixed deep) built & passed under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` (`1,860 kB` RSS, exit `0`, flat exit-free codegen) |
| 3 | `smf_stale_row_stops_simple_run_2026-12-31` | P2 | `verification_pending` | **`closed`** | **CLOSED (`allowed_common_global`)** — live `$S2_WL run`: stale manifest row after interface edit cleanly falls back (`v2=12`, RC=`0`); corrupted/absent `iface_digest` on unchanged source refused (`SMF-E-IFACE-MISMATCH` / `SMF-E-IFACE-MISSING`, RC=`1`) |
| 4 | `kernel_launch_dim_needs_annotation_2026-12-31` | P3 | `verification_pending` | **`closed`** | **CLOSED (`allowed_common_global`)** — `$S2_WL check` RC=`0` on inferred dims (`f.to_i64() / 2`, `if c: 2 else: 3`), RC=`1` on text dim; `$S2_WL native-build --backend llvm` RC=`0`, exec `kl_ok x=609 y=807`, RC=`0` |
| 5 | `native_text_literal_copied_into_container_2026-12-31` | P2 | `verification_pending` | **`closed`** | **CLOSED (`allowed_common_global`)** — fixtures `main.spl` (RC=0 `48,960 kB` under `ulimit -v 65536`; RC=3 `48,196 kB` under `ulimit -v 131072`), `owners.spl` (RC=0/3 `wrong=0 shared-7`), and prevention `PROBE_SRC` (RC=0 `bad=0 lit_kib=144 param_kib=4`; RC=3 `bad=0 lit_kib=136 param_kib=4`) all PASS under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` |
| 6 | `question_mark_in_plain_return_function_2026-12-31` | P2 | `verification_pending` | `verification_pending` | **HELD** — local `b.slot?` cleanly refused with `[E-RETURN-TYPE] (?)` (RC=`1`), valid `Option`/`Result` `?` passes (`qm_good=41,2`, RC=`0`), **but** blocker `blk_cvc_qm_imported_operand` (`s.get_table("a")?` & `self.s.get_table("a")?` on imported class `Store` in `[text]`-returning functions) still exits `0` with zero diagnostics |
| 7 | `selfhosted_run_misses_core_interpreter_externs_2026-12-31` | P2 | `verification_pending` | **`closed`** | **CLOSED (`allowed_common_global`)** — live `$S2_WL run` invokes all 3 repaired core-interpreter externs (`rt_path_dirname`, `rt_string_byte_at`, `rt_is_debug_mode_enabled`) plus `rt_path_join` and `rt_file_read_text`: `B7_ALL_PASS`, RC=`0`, zero `unbound extern function` |
| 8 | `unit_plan_drops_relative_unbraced_member_import_2026-12-31` | P2 | `verification_pending` | **`closed`** | **CLOSED (`allowed_common_global`)** — live `$S2_WL native-build --backend llvm` on `test/fixtures/compiler/reexport_enum_array` builds cleanly (RC=`0`, zero `FILE-WORKER-E-CLOSURE-INCOMPLETE`) and exits `23`; fresh 2-module `use .helper.Answer`/`use .helper.make_answer` builds cleanly and prints `b8_unbraced=42` (RC=`0`) |
| 9 | `struct_cycle_through_trait_object_copied_whole_2026-12-31` | P2 | `verification_pending` | `verification_pending` | **HELD** — single-module/mixed/Hidden probes stay linear (`3,456-3,720 kB`), **but** 4-module `file->obj` probe (`N=800`) still copies quadratically: `799` in `0:08.00` at **`1,798,476 kB`** (~1.71 GiB) Max RSS |
| 10 | `web_page_text_node_value_lost_across_scripts_2026-12-31` | P2 | `verification_pending` | `verification_pending` | **HELD** — `$S2_WL native-build --backend llvm --source src/lib --entry .../web_probe.spl --entry-closure --threads 4` (832-module `BrowserSession` closure) parsed cleanly (0 errors) and lowered 6/832 HIR modules at 166.5s before timing out at `600s` (`RC=124`) |
| 11 | `web_host_reparse_drops_comments_2026-12-31` | P3 | `verification_pending` | `verification_pending` | **HELD** — same 832-module `BrowserSession` closure timed out at `600s` (`RC=124`) at HIR 6/832 on `$S2_WL native-build --backend llvm` |
| 12 | `core_interpreter_star_import_misses_reexported_names_2026-12-26` | P2 | `verification_pending` | `verification_pending` | **HELD** — `$S2_WL run` timed out during HIR lowering on all 3 required specs: `star_import_reexport_spec.spl` (600s, `RC=124`, HIR 2/277 `lib.io_runtime`), `star_import_ambiguity_spec.spl` (600s, `RC=124`, HIR 1/277 `lib.nogc_async_mut.spec`), `core_array_cow_spec.spl` (240s, `RC=124`, HIR 1/277 `lib.nogc_async_mut.spec`) |

**Totals:** `6 CLOSED` (`#2, #3, #4, #5, #7, #8`), `6 HELD verification_pending` (`#1, #6, #9, #10, #11, #12`).

---

## Detailed Live Verification Transcripts

### 1. `struct_param_copied_when_callee_is_imported_2026-12-31` — HELD (`verification_pending`)

- **Commands:**
  ```sh
  "$S2_WL" native-build --backend llvm --source "$TMPDIR/verify/b1/repro" --entry "$TMPDIR/verify/b1/repro/main.spl" --entry-closure --threads 1 --cache-dir "$TMPDIR/verify/b1/repro_cache" -o "$TMPDIR/verify/b1/repro_bin"
  SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 /usr/bin/time -v "$TMPDIR/verify/b1/repro_bin"

  "$S2_WL" native-build --backend llvm --source "$TMPDIR/verify/b1/bench" --entry "$TMPDIR/verify/b1/bench/main.spl" --entry-closure --threads 1 --cache-dir "$TMPDIR/verify/b1/bench_cache" -o "$TMPDIR/verify/b1/bench_bin"
  SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 /usr/bin/time -v "$TMPDIR/verify/b1/bench_bin"
  objdump -d "$TMPDIR/verify/b1/bench_bin" | awk '/<[^>]*reader>:/,/^$/' | grep 'call'

  "$S2_WL" native-build --backend llvm --source "$TMPDIR/verify/b1/prev" --entry "$TMPDIR/verify/b1/prev/main.spl" --entry-closure --threads 1 --cache-dir "$TMPDIR/verify/b1/prev_cache" -o "$TMPDIR/verify/b1/prev_bin"
  SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 "$TMPDIR/verify/b1/prev_bin"

  "$S2_WL" native-build --backend llvm --source "$TMPDIR/verify/b1/coll" --entry "$TMPDIR/verify/b1/coll/coll_main.spl" --entry-closure --threads 1 --cache-dir "$TMPDIR/verify/b1/coll_cache" -o "$TMPDIR/verify/b1/coll_bin"
  SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 "$TMPDIR/verify/b1/coll_bin"
  ```
- **Observed Results:**
  - 3-module repro (`repro_bin`, RC=`0`, `1,912 kB` Max RSS): exact values (`bump 22`, `qual 24`, `weight 38`, `neg_push -19`, `methods 6`, `if_fresh -9 101`, `if_place 70 30 60`, `ok_err 22 missing`, `some_none 11 -9`, `eval -9 11`, `caller 10 20`).
  - 3-module prevention (`prev_bin`, RC=`0`): exact caller/snapshot isolation across all 12 checks (`own_global 11`, `shared_snap 10010 global_now=888`, ..., `do_block_iso r1=1010 r2=1010 caller=10`, `match_block_iso r1=899 r2=899 fresh=899 caller=10`).
  - 3-hop same-named collision (`coll_bin`, RC=`0`): `coll_3hop r1=27 r2=28 b_mut=2 caller=10`.
  - **2-file benchmark (`bench_bin`, RC=`0`, FAIL on O(1) zero-copy criterion):**
    ```text
    500 entries: 15930 us, total 10700
    1000 entries: 32963 us, total 10700
    2000 entries: 76210 us, total 10700
    Elapsed: 0:00.13, Maximum resident set size (kbytes): 58352
    ```
  - `objdump -d` of `reader` in `bench_bin` shows `call 6c80 <__simple_m6_clone_5962f0e1488654d1_c1>` right on function entry!
  - `--build-mode=phased` check: `error: refused: (USER APPROVAL REQUIRED) --build-mode=phased (phased HIR/MIR/OBJ) is permanently disabled; only file -> obj builds are supported`.
  - **Root cause for HOLD:** PR `#22924` disabled cross-module `provider_method_modules` body audit in unit-scoped `file->obj` mode (`mir_unit_scoped=true`) without propagating a body-invalidating cross-unit harmlessness summary, so default Stage-2 `native-build` still clones the struct parameter on every call.

---

### 2. `native_struct_refill_exit_frees_add_blocks_2026-12-31` — CLOSED (`allowed_common_global`)

- **Commands:**
  ```sh
  "$S2_WL" native-build --backend llvm --threads 1 --cache-dir "$TMPDIR/verify/b2/cache" -o "$TMPDIR/verify/b2/flat_prev_bin" "$TMPDIR/verify/b2/flat_prev.spl"
  SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 /usr/bin/time -v "$TMPDIR/verify/b2/flat_prev_bin"
  objdump -d "$TMPDIR/verify/b2/flat_prev_bin" | awk '/<.*big20_r5>:/,/^$/' | grep -c 'call.*rt_free'
  objdump -d "$TMPDIR/verify/b2/flat_prev_bin" | awk '/<.*big20_r5>:/,/^$/' | grep -Ec '\b(je|jne|jz|jnz|jl|jg|jle|jge|ja|jb)\b'
  ```
- **Observed Results:**
  - Build: `B2_BUILD_RC=0` (6.5s).
  - Execution under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`: `B2_RUN_RC=0`, `0:00.00`, `1,860 kB` Max RSS:
    ```text
    early=11,21,23
    ret_local=11,10,2,40,13,50
    ret_holder=6,10,1,2,27,2,8,37,3
    mixed=32,29,61
    big20=42400
    orig=1,10,2,20
    ```
  - Disassembly of `big20_r5`: `140` `rt_free` calls (20 locals x 6 returns + 20 body refills) and only `145` total conditional branches across the entire function (confirming flat straight-line exit-free codegen rather than the +700-block per-local branch explosion).

---

### 3. `smf_stale_row_stops_simple_run_2026-12-31` — CLOSED (`allowed_common_global`)

- **Setup:** Populated `build/smf/manifest.sdn` (version `36`, `abi_digest=c8985609b2c15160c87c606e2482b107c0885a8b447eb91243d9eb654ad7a986`, `source_hash=-3757737523986419498` matching `live_b3_v1.spl`, `iface_digest="sha256:v1_stale_iface"`, `live_b3.smf` present) and tested live `$S2_WL run build/smf/live_b3.spl` across three cases (cleaned up `build/smf` immediately afterward):
  - **Case A (stale manifest row after interface edit V1 -> V2):**
    - Output: `v2=12`
    - Exit code: `B3_CASE_A_RC=0` (clean cache miss and full interpret fallback; zero `SMF-E-IFACE-MISMATCH`).
  - **Case B (unchanged V1 source with corrupted `iface_digest`):**
    - Output: `Runtime error in build/smf/live_b3.spl: SMF-E-IFACE-MISMATCH: refused cached SMF for 'build/smf/live_b3.spl'`
    - Exit code: `B3_CASE_B_RC=1` (fail-closed refusal preserved).
  - **Case C (unchanged V1 source with absent `iface_digest=""`):**
    - Output: `Runtime error in build/smf/live_b3.spl: SMF-E-IFACE-MISSING: refused cached SMF for 'build/smf/live_b3.spl'`
    - Exit code: `B3_CASE_C_RC=1` (fail-closed refusal preserved).

---

### 4. `kernel_launch_dim_needs_annotation_2026-12-31` — CLOSED (`allowed_common_global`)

- **Commands:**
  ```sh
  "$S2_WL" check "$TMPDIR/verify/b4/kl_probe.spl"
  "$S2_WL" check "$TMPDIR/verify/b4/kl_bad.spl"
  "$S2_WL" native-build --backend llvm --threads 1 --cache-dir "$TMPDIR/verify/b4/cache" -o "$TMPDIR/verify/b4/kl_bin" "$TMPDIR/verify/b4/kl_probe.spl"
  "$TMPDIR/verify/b4/kl_bin"
  ```
- **Observed Results:**
  - `kl_probe.spl` (`block: f.to_i64() / 2`, `val g = if c: 2 else: 3; grid: g`, `val b = f.to_i64() / 2; grid: if c: 2 else: 3, block: b`): `$S2_WL check` -> `B4_CHECK_OK_RC=0` (zero errors).
  - `kl_bad.spl` (`grid: s` where `s: text`): `$S2_WL check` -> `B4_CHECK_BAD_RC=1`, `HIR lowering error: kernel launch <<<>>> grid must be an int or a 3-tuple of ints, got text`.
  - `$S2_WL native-build --backend llvm` on `kl_probe.spl`: `B4_BUILD_RC=0`; execution prints `kl_ok x=609 y=807`, `B4_RUN_RC=0`.

---

### 5. `native_text_literal_copied_into_container_2026-12-31` — CLOSED (`allowed_common_global`)

- **Commands & Observed Results (all built with `$S2_WL native-build --backend llvm --threads 1` and executed under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):**
  - `test/fixtures/native_text_literal_in_list/main.spl` (`SIMPLE_NATIVE_TEXT_RC=0`, `ulimit -v 65536`): `wrong=0 left=1 first name`, `0:01.31`, Max RSS `48,960 kB`, `B5_MAIN_RC0=0`.
  - `test/fixtures/native_text_literal_in_list/main.spl` (`SIMPLE_NATIVE_TEXT_RC=3`, `ulimit -v 131072`): `wrong=0 left=1 first name`, `0:01.85`, Max RSS `48,196 kB`, `B5_MAIN_RC3=0`.
  - `test/fixtures/native_text_literal_in_list/owners.spl` (`SIMPLE_NATIVE_TEXT_RC=0`, `ulimit -v 65536`): `wrong=0 shared-7`, `B5_OWNERS_RC0=0`.
  - `test/fixtures/native_text_literal_in_list/owners.spl` (`SIMPLE_NATIVE_TEXT_RC=3`, `ulimit -v 65536`): `wrong=0 shared-7`, `B5_OWNERS_RC3=0`.
  - Prevention `PROBE_SRC` (`SIMPLE_NATIVE_TEXT_RC=0`): `bad=0 lit_kib=144 param_kib=4`, Max RSS `1,920 kB`, `B5_PREV_RC0=0`.
  - Prevention `PROBE_SRC` (`SIMPLE_NATIVE_TEXT_RC=3`): `bad=0 lit_kib=136 param_kib=4`, Max RSS `1,888 kB`, `B5_PREV_RC3=0`.

---

### 6. `question_mark_in_plain_return_function_2026-12-31` — HELD (`verification_pending`)

- **Commands & Observed Results:**
  - `"$S2_WL" check "$TMPDIR/verify/b6/qm_bad_local.spl"` -> `B6_BAD_LOCAL_RC=1`, `error[E1003] [E-RETURN-TYPE] (?) a value of type Slot? leaves function pick where i64 is declared`.
  - `"$S2_WL" run "$TMPDIR/verify/b6/qm_bad_local.spl"` -> `B6_RUN_BAD_RC=1`.
  - `"$S2_WL" check "$TMPDIR/verify/b6/qm_good_opt.spl"` -> `B6_GOOD_OPT_RC=0`; `"$S2_WL" run` -> `qm_good=41,2`, `B6_RUN_GOOD_RC=0`.
  - **BLOCKER CHECK (`blk_cvc_qm_imported_operand`):**
    `SIMPLE_LIB="$TMPDIR/verify/b6:src" "$S2_WL" check "$TMPDIR/verify/b6/consumer_mod.spl"` (testing `self.s.get_table("a")?` through a field and `s.get_table("a")?` through a parameter on imported class `Store` in `[text]`-returning functions):
    - Observed: **`B6_IMPORTED_METHOD_RC=0`** (ZERO `[E-RETURN-TYPE] (?)` diagnostics reported!).
  - Blocker `blk_cvc_qm_imported_operand` remains unresolved; held `verification_pending`.

---

### 7. `selfhosted_run_misses_core_interpreter_externs_2026-12-31` — CLOSED (`allowed_common_global`)

- **Commands & Observed Results:**
  - `"$S2_WL" run "$TMPDIR/verify/b7/externs_full_probe.spl"` invoking all 3 repaired core-interpreter externs (`rt_path_dirname`, `rt_string_byte_at`, `rt_is_debug_mode_enabled`) plus `rt_path_join` and `rt_file_read_text`:
    ```text
    b7_full d1=/a/b d2= d3=/ j1=/a/b/c.spl bytes=65,66,67,195,0 dbg=false read_ok=true
    B7_ALL_PASS
    B7_FULL_RC=0
    ```
  - Zero `unbound extern function` errors across all 5 runtime calls in live `$S2_WL run` (160 ms).
  - Note: Running the full 277-module `test/01_unit/compiler/interpreter/star_import_reexport_spec.spl` via `$S2_WL run` timed out at 600s (`RC=124`) during HIR lowering of `lib.io_runtime` (module 2/277) before reaching interpreter execution; that HIR-lowering timeout is tracked under Bug 12 (`core_interpreter_star_import_misses_reexported_names_2026-12-26`), separate from `interpreter_run_abi.spl` extern bindings.

---

### 8. `unit_plan_drops_relative_unbraced_member_import_2026-12-31` — CLOSED (`allowed_common_global`)

- **Commands & Observed Results:**
  - Direct `$S2_WL native-build` of `test/fixtures/compiler/reexport_enum_array` (`main.spl` has `use .bridge.Value` unbraced):
    ```sh
    "$S2_WL" native-build --backend llvm --source test/fixtures/compiler/reexport_enum_array \
      --entry test/fixtures/compiler/reexport_enum_array/main.spl --entry-closure --threads 1 \
      --cache-dir "$TMPDIR/verify/b8_cache" -o "$TMPDIR/verify/b8_bin"
    "$TMPDIR/verify/b8_bin"
    ```
    - Build: RC=`0` (`Artifact published`, zero `FILE-WORKER-E-CLOSURE-INCOMPLETE`).
    - Execution: **`B8_BIN_RC=23`** (exact expected exit code from `native_reexport_enum_array_spec.spl`).
  - Additional fresh 2-module relative unbraced member import probe (`use .helper.Answer` and `use .helper.make_answer`):
    - Build: RC=`0` (`Artifact published`, 2/2 objects linked).
    - Execution: `b8_unbraced=42`, **`B8_EXTRA_RC=0`**.
  - Note: The `std.spec` wrapper invocation `$S2_WL run test/03_system/compiler/native_reexport_enum_array_spec.spl` timed out at 180s (`RC=124`) while HIR-lowering `lib.nogc_async_mut.spec` (module 2/114), prior to invoking its nested `native-build`; running the exact nested `native-build` command directly on `$S2_WL` passed 100%.

---

### 9. `struct_cycle_through_trait_object_copied_whole_2026-12-31` — HELD (`verification_pending`)

- **Commands & Observed Results (`$S2_WL native-build --backend llvm`, executed under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):**
  - Single-module `N=1000` default: `999`, `0:00.00`, Max RSS `3,456 kB`, `B9_DEF_RC=0`.
  - Single-module `N=1000` `SIMPLE_NATIVE_TEXT_RC=3`: `999`, `0:00.00`, Max RSS `3,656 kB`, `B9_RC3_RC=0`.
  - Mixed cyclic + non-cyclic isolation: `chain=999 mixed=10:777 holder=42:42:123:456 outer=55:66`, `0:00.00`, Max RSS `3,720 kB`, `B9_MIX_RC=0`.
  - Multi-module `Hidden?`/`[Hidden]`: `42,142`, `B9_HID_RC=0`.
  - **4-module separate-compilation `file->obj` probe (`N=800`, `--source ... --entry ... --entry-closure`):**
    - Output: `799`, `B9_4MOD_RC=0`, Elapsed `0:08.00`, **Maximum resident set size: `1,798,476 kB` (~1.71 GiB)** (FAILS `<30,000 kB` linear limit — still copies quadratically across separate `file->obj` compilation units!).
  - Held `verification_pending`.

---

### 10 & 11. `web_page_text_node_value_lost_across_scripts_2026-12-31` & `web_host_reparse_drops_comments_2026-12-31` — HELD (`verification_pending`)

- **Command:**
  ```sh
  timeout 600 "$S2_WL" native-build --backend llvm --source src/lib \
    --entry "$TMPDIR/verify/b10_11/web_probe.spl" --entry-closure --threads 4 \
    --cache-dir "$TMPDIR/verify/b10_11/cache" -o "$TMPDIR/verify/b10_11/web_probe_bin"
  ```
- **Observed Result:**
  - Selected `832` modules (`file-worker unit-dispatch total=832 pure=0 macro=11 aop=19 tldr=802`), parsed cleanly (`failed=0`), entered HIR and lowered `6/832` modules by `elapsed_ms=166535` (`lib.gc_async_mut.gpu.browser_engine.dom`), then made no further HIR progress before hitting the 600s timeout (`B10_11_BUILD_RC=124`).
  - Both bugs held `verification_pending`.

---

### 12. `core_interpreter_star_import_misses_reexported_names_2026-12-26` — HELD (`verification_pending`)

- **Commands & Observed Results:**
  - `SIMPLE_LIB=src SIMPLE_BINARY="$S2_WL" SIMPLE_BIN="$S2_WL" timeout 600 /usr/bin/time -v "$S2_WL" run test/01_unit/compiler/interpreter/star_import_reexport_spec.spl`:
    - Parsed 277/277 modules in 76.8s, lowered HIR 2/277 (`lib.nogc_async_mut.spec`), stalled on `lib.io_runtime` until 600s timeout (`B12_REEXPORT_RC=124`).
  - `SIMPLE_LIB=src SIMPLE_BINARY="$S2_WL" SIMPLE_BIN="$S2_WL" timeout 600 /usr/bin/time -v "$S2_WL" run test/01_unit/compiler/interpreter/star_import_ambiguity_spec.spl`:
    - Parsed 277/277 modules in 102.9s, lowered HIR 1/277, stalled on `lib.nogc_async_mut.spec` until 600s timeout (`B12_AMBIG_RC=124`).
  - `SIMPLE_LIB=src SIMPLE_BINARY="$S2_WL" SIMPLE_BIN="$S2_WL" timeout 240 sh -c 'ulimit -v 25165824; /usr/bin/time -v "$1" run test/01_unit/compiler/interpreter/core_array_cow_spec.spl' _ "$S2_WL"`:
    - Parsed 277/277 modules in 75.5s, lowered HIR 1/277, stalled on `lib.nogc_async_mut.spec` until 240s timeout (`B12_COW_RC=124`).
  - Blocker `blk_stage3a_rebuild_with_fix` remains unsatisfied; held `verification_pending`.
