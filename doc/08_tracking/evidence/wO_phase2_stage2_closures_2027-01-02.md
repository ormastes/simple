# Wave O Phase 2 Stage-2 LLVM Verification & Closure Evidence (2027-01-02)

- **Lane / Branch:** `rel100-wO-phase2` (`work/rel100-wO-phase2-stage2-closures`, base `origin/release/1.0.0` at `37aa7f62c9`)
- **Host Environment:** `linux_x86_64`
- **Admitted Stage-2 Pure-Simple LLVM Binary (`S2_WO`):**
  - Path: `/home/yoon/dev/wt-rel100-wA-coord/build/stage2_wO_out/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple`
  - Admission Receipt: `/home/yoon/dev/wt-rel100-wA-coord/build/stage2_wO_out/stage3/x86_64-unknown-linux-gnu/stage2-admitted/admission.env` (`status=admitted`)
  - Source SHA: `f72882f35e1772c6a65ef5bf35cd1a4632d9c55a` (`release/1.0.0`, includes PRs `#22981`, `#22988`, `#22991`, `#22995`, `#23011`)
  - Candidate SHA-256 (verified via `sha256sum`): `c1aa9ce1a1f0de8058d7b86233cf169be6a9b29d7610d8bc4be837472f4c09f2`
  - Admission Identity: `f2056ebdb27abec157a666dff9870745730dd0a281381059b750afb01b71a426`

## Summary: 6 CLOSED (`allowed_common_global`), 2 HELD (`verification_pending`)

| # | Sev | Bug ID | Fix PR | Prior Status | New Status | Live `S2_WO` Verdict |
|---|-----|--------|--------|--------------|------------|----------------------|
| 1 | P1 | `struct_param_copied_when_callee_is_imported_2026-12-31` | `#22981`/`#22995` | `verification_pending` | `verification_pending` | **HELD** — `S2_WO native-build --backend llvm` still emits `__simple_m6_clone_*` (`CLONES=1`) in `reader` and scales O(N) (`500/1000/2000 = 16,184/27,794/70,674 us`, `57,840 kB` RSS default; `21,849/34,762/70,553 us`, `57,356 kB` non-TLDR); `file-worker` uses unit-reuse + TLDR/skeleton surfaces which `#22995` fails closed |
| 2 | P2 | `struct_cycle_through_trait_object_copied_whole_2026-12-31` | `#22981`/`#22995` | `verification_pending` | **`closed`** | **CLOSED** — 4-module `file->obj` (`N=800`, `SIMPLE_MEM_HARDEN=1`): `799` in `0:00.01`, Max RSS **`7,876 kB`** (down 228x from `1,798,476 kB`); 5-module non-cyclic `Hidden`: `42,142`; single-module `N=1000` default/`RC=3`: `999` (`3,192`/`3,196 kB`), all `RC=0` |
| 3 | P2 | `question_mark_in_plain_return_function_2026-12-31` | `#22981` | `verification_pending` | **`closed`** | **CLOSED** — cross-module imported `Store.get_table("a")?` (Option) and `Store.fetch_result("a")?` (Result) via param & field refused by `$S2_WO check` (`RC=1`, 2 `[E-RETURN-TYPE] (?)` errors each) and `$S2_WO native-build --backend llvm` (`RC=1`); valid `Option`/`Result` `?` passes `check` (`RC=0`) and `native-build` (`qm_good=a,b,c,d`, `RC=0`) |
| 4 | P3 | `native_importer_takes_value_of_function_without_result_2026-12-31` | `#22988` | `verification_pending` | **`closed`** | **CLOSED** — both cold (`SIMPLE_FRONTEND_CACHE=0 SIMPLE_UNIT_TLDR_IMPORTS=0`) and warm cache `file->obj`: `B12_REPRO` prints `() 4` (`W-UNIT-VALUE-USED count=1`, `RC=0`), `B12_PREV` prints `() () 5 7 60` (`W-UNIT-VALUE-USED count=2`, 0 false positives, `RC=0`) |
| 5 | P3 | `native_record_print_empty_option_field_form_2026-12-31` | `#22991` | `verification_pending` | **`closed`** | **CLOSED** — `S2_WO native-build --backend llvm` repro (`Plain`/`Box<i64>` bare `nil` vs `:?` `Option::None`) and 12-line prevention matrix (plain, generic `i64/text/f64/bool`, nested `Node`, `Some` vs `nil`) match verbatim (`RC=0`) |
| 6 | P2 | `native_class_method_prints_own_optional_field_as_pair_2026-12-31` | `#22991` | `verification_pending` | **`closed`** | **CLOSED** — `S2_WO native-build --backend llvm` repro (`St<T>.show()` -> `hi`, `5`, `1.5`, `true`, `nil`, zero `(false, 0)`) and 8-line prevention matrix (`bare`, `nil`, `dbg`, `dbgn`, `typed`, `peek`, `free`, `mut`) match verbatim (`RC=0`) |
| 7 | P2 | `before_advice_runs_before_struct_param_copy_2026-12-31` | `#23011` | `verification_pending` | **`closed`** | **CLOSED** — `S2_WO native-build --backend llvm` (`SIMPLE_MEM_HARDEN=1`): leaf `reads(shared)` -> `5 then 105`, non-leaf `reads_copied(shared)` -> `5 then 105`, multi-priority -> `ABR:5:115`, no-advice leaf -> `5` (`0` `__simple_m6_clone` calls), all `RC=0` |
| 8 | P2 | `hot_swap_state_migration_has_no_loader_caller_2027-01-02` | `#23011` | `verification_pending` | `verification_pending` | **HELD** — `S2_WO` binary contains compiled `SMF-E-HOTSWAP-*` diagnostics, but live `S2_WO run` hit 24,000 MB RSS guard parsing `module_loader_compat.spl` (`27,420 MB` full / `26,162 MB` isolated 178-module closure, `RC=143`) and `S2_WO native-build --backend llvm` timed out at 180s (`RC=124`, HIR `6/178`) |

### Bonus Checks (90s Bounded Probes — Left Untouched in `verification_pending`)
- `web_page_text_node_value_lost_across_scripts_2026-12-31` & `web_host_reparse_drops_comments_2026-12-31`: `timeout 90 "$S2_WO" native-build --backend llvm --source src/lib ... --entry web_probe.spl --entry-closure --threads 4` timed out at 90s (`BONUS_WEB_BUILD_RC=124`) after loading 1,694 files.
- `core_interpreter_star_import_misses_reexported_names_2026-12-26`: `SIMPLE_LIB=src timeout 90 "$S2_WO" run test/01_unit/compiler/interpreter/star_import_reexport_spec.spl` was killed by `kill_simple_monitor` at `34,703 MB >= 24,000 MB` (`BONUS_STAR_RUN_RC=143`) at parse 6/277.

---

## Detailed Live `S2_WO` Verification Transcripts

### 1. `struct_param_copied_when_callee_is_imported_2026-12-31` — HELD (`verification_pending`)
- **2-file benchmark (`qty.spl` + `main.spl`, default `file->obj`):**
  ```text
  B1_BENCH_BUILD_RC=0
  B1_BENCH_RUN_RC=0
  500 entries: 16184 us, total 10700
  1000 entries: 27794 us, total 10700
  2000 entries: 70674 us, total 10700
  Elapsed: 0:00.12, Maximum resident set size (kbytes): 57840
  B1_BENCH_READER_CLONE_CALLS=1
  ```
- **2-file benchmark (`SIMPLE_FRONTEND_CACHE=0 SIMPLE_UNIT_TLDR_IMPORTS=0`):**
  ```text
  B1_NOTLDR_BUILD_RC=0
  B1_NOTLDR_RUN_RC=0
  500 entries: 21849 us, total 10700
  1000 entries: 34762 us, total 10700
  2000 entries: 70553 us, total 10700
  Elapsed: 0:00.13, Maximum resident set size (kbytes): 57356
  B1_NOTLDR_READER_CLONES=1
  ```
- **3-module transitive + fresh + method + stateful (`leaf.spl` + `qty.spl` + `main.spl`):**
  ```text
  B1_3MOD_BUILD_RC=0
  r1=11 r2=29 r3=-14 r4=-9 r5=10 caller=10
  B1_3MOD_RUN_RC=0
  B1_3MOD_reader_bench_CLONES=1
  B1_3MOD_reader_transitive_CLONES=1
  B1_3MOD_reader_fresh_and_methods_CLONES=1
  B1_3MOD_reader_checked_result_CLONES=1
  B1_3MOD_reader_stateful_must_copy_CLONES=1
  ```
- **Root Cause for HOLD:** Real `S2_WO` `file-worker` runs with `[file-worker-unit-reuse]` (`SIMPLE_FILE_WORKER_REUSE`) and loads imported module surfaces via TLDR (`summaries=1`) / skeleton parses (`encoded_source_index = -2`). PR `#22995` explicitly failed closed on BOTH `SIMPLE_FILE_WORKER_REUSE` (`register_surface_rsf_harmless_rows_v1` returns `0`) and TLDR/skeleton surfaces (`rsf_summary_digest_v1 == ""`), so zero RSF harmlessness rows reach `MirLowering` in live `S2_WO native-build`.

### 2. `struct_cycle_through_trait_object_copied_whole_2026-12-31` — CLOSED (`allowed_common_global`)
- **4-module separate-compilation `file->obj` (`mod_a`/`mod_b`/`mod_c`/`mod_d`/`main`, `N=800`, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):**
  ```text
  B2_4MOD_BUILD_RC=0
  B2_4MOD_RUN_RC=0
  799
  Elapsed: 0:00.01, Maximum resident set size (kbytes): 7876
  ```
- **5-module non-cyclic `Hidden?` + `[Hidden]` deep-copy isolation (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):**
  ```text
  B2_NONCYC_BUILD_RC=0
  42,142
  B2_NONCYC_RUN_RC=0
  ```
- **Single-module `N=1000` default and `SIMPLE_NATIVE_TEXT_RC=3` (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):**
  ```text
  B2_SINGLE_BUILD_RC=0
  B2_SINGLE_DEF_RC=0 OUT=999 (0:00.00, 3192 kB)
  B2_SINGLE_RC3_RC=0 OUT=999 (0:00.00, 3196 kB)
  ```

### 3. `question_mark_in_plain_return_function_2026-12-31` — CLOSED (`allowed_common_global`)
- **Cross-module imported `Store.get_table("a")?` (Option) via param & field (`$S2_WO check`):**
  - `B3_OPT_CHECK_RC=1`, `✗ 2 error(s) found in 1 of 1 file(s)`:
    - `4:13: error[E1003] [E-RETURN-TYPE] (?) a value of type Table? leaves function via_param where [text] is declared`
    - `10:17: error[E1003] [E-RETURN-TYPE] (?) a value of type Table? leaves function via_field where [text] is declared`
- **Cross-module imported `Store.fetch_result("a")?` (Result) via param & field (`$S2_WO check`):**
  - `B3_RES_CHECK_RC=1`, `✗ 2 error(s) found in 1 of 1 file(s)`:
    - `4:13: error[E1003] [E-RETURN-TYPE] (?) a value of type Result<Table, text> leaves function via_param_res where [text] is declared`
    - `10:17: error[E1003] [E-RETURN-TYPE] (?) a value of type Result<Table, text> leaves function via_field_res where [text] is declared`
- **Cross-module imported `Store.get_table("a")?` (`$S2_WO native-build --backend llvm`):**
  - `B3_OPT_NATIVE_RC=1`, both `via_param` and `via_field` refused with `error[E1003] [E-RETURN-TYPE] (?)`.
- **Cross-module valid `Option`/`Result` `?` (`consumer_good.spl`):**
  - `B3_GOOD_CHECK_RC=0`, `B3_GOOD_BUILD_RC=0`, output `qm_good=a,b,c,d`, `B3_GOOD_RUN_RC=0`.

### 4. `native_importer_takes_value_of_function_without_result_2026-12-31` — CLOSED (`allowed_common_global`)
- **Cold skeleton (`SIMPLE_FRONTEND_CACHE=0 SIMPLE_UNIT_TLDR_IMPORTS=0`):**
  - `B12_REPRO`: `B4_REPRO_COLD_BUILD_RC=0`, `W-UNIT-VALUE-USED count=1`, output `() 4`, `RC=0`.
  - `B12_PREV`: `B4_PREV_COLD_BUILD_RC=0`, `W-UNIT-VALUE-USED count=2` (`plain`, `bare_ret`; 0 false positives on `read`/`give`/`tail_call`), output `() () 5 7 60`, `RC=0`.
- **Warm cache (cached provider surface + modified `main.spl`):**
  - `B12_REPRO`: `B4_REPRO_WARM_BUILD_RC=0`, `W-UNIT-VALUE-USED count=1`, output `() 4`, `RC=0`.
  - `B12_PREV`: `B4_PREV_WARM_BUILD_RC=0`, `W-UNIT-VALUE-USED count=2`, output `() () 5 7 60`, `RC=0`.

### 5. `native_record_print_empty_option_field_form_2026-12-31` — CLOSED (`allowed_common_global`)
- **Repro (`$S2_WO native-build --backend llvm`):** `B5_REPRO_BUILD_RC=0`, `B5_REPRO_RUN_RC=0`:
  ```text
  Plain(top: nil, n: 1)
  Plain(top: Option::None, n: 1)
  Box(top: nil, n: 1)
  Box(top: Option::None, n: 1)
  ```
- **Prevention matrix (`$S2_WO native-build --backend llvm`):** `B5_PREV_BUILD_RC=0`, `B5_PREV_RUN_RC=0`:
  ```text
  p_bare=Plain(top: nil, n: 1)|Plain(top: Option::Some(5), n: 1)
  p_dbg=Plain(top: Option::None, n: 1)|Plain(top: Option::Some(5), n: 1)
  bi_bare=Box(top: nil, n: 2)|Box(top: Option::Some(9), n: 2)
  bi_dbg=Box(top: Option::None, n: 2)|Box(top: Option::Some(9), n: 2)
  bt_bare=Box(top: nil, n: 3)|Box(top: Option::Some(ok), n: 3)
  bt_dbg=Box(top: Option::None, n: 3)|Box(top: Option::Some(ok), n: 3)
  bf_bare=Box(top: nil, n: 4)|Box(top: Option::Some(1.5), n: 4)
  bf_dbg=Box(top: Option::None, n: 4)|Box(top: Option::Some(1.5), n: 4)
  bb_bare=Box(top: nil, n: 5)|Box(top: Option::Some(true), n: 5)
  bb_dbg=Box(top: Option::None, n: 5)|Box(top: Option::Some(true), n: 5)
  node_bare=Node(v: 1, next: Option::Some(Node(v: 2, next: nil)))
  node_dbg=Node(v: 1, next: Option::Some(Node(v: 2, next: Option::None)))
  ```

### 6. `native_class_method_prints_own_optional_field_as_pair_2026-12-31` — CLOSED (`allowed_common_global`)
- **Repro (`$S2_WO native-build --backend llvm`):** `B6_REPRO_BUILD_RC=0`, `B6_REPRO_RUN_RC=0`:
  ```text
  hi
  5
  1.5
  true
  nil
  ```
- **Prevention matrix (`$S2_WO native-build --backend llvm`):** `B6_PREV_BUILD_RC=0`, `B6_PREV_RUN_RC=0`:
  ```text
  bare:hi|5|1.5|true|false
  nil:nil|nil|nil|nil
  dbg:Option::Some(hi)|Option::Some(5)|Option::Some(1.5)|Option::Some(true)|Option::Some(false)
  dbgn:Option::None|Option::None|Option::None|Option::None
  typed:hi|5|1.5|true|nil
  peek:hi|5|1.5|true|-1
  free:hi|5|1.5|true|nil
  mut:-42|2.25|false|nil|-42|2.25
  ```

### 7. `before_advice_runs_before_struct_param_copy_2026-12-31` — CLOSED (`allowed_common_global`)
- **All 4 probes (`$S2_WO native-build --backend llvm`, executed under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):**
  ```text
  B7_leaf: BUILD_RC=0 RUN_RC=0 OUT=5 then 105
  B7_nonleaf: BUILD_RC=0 RUN_RC=0 OUT=5 then 105
  B7_multi: BUILD_RC=0 RUN_RC=0 OUT=ABR:5:115
  B7_noadv: BUILD_RC=0 RUN_RC=0 OUT=5
  B7_noadv_CLONES=0
  ```

### 8. `hot_swap_state_migration_has_no_loader_caller_2027-01-02` — HELD (`verification_pending`)
- `strings "$S2_WO"` confirms `S2_WO` contains compiled diagnostics (`SMF-E-HOTSWAP-NOT-LOADED`, `SMF-E-HOTSWAP-NOT-PINNED`, `SMF-E-HOTSWAP-MIGRATION-ABI`, `SMF-E-HOTSWAP-MIGRATION-FAILED`).
- **Full-repo closure (`hotswap_probe.spl`, 1,670 modules):**
  - `$S2_WO native-build --backend llvm`: timed out at 180s (`B8_NATIVE_BUILD_RC=124`).
  - `$S2_WO run`: killed by `kill_simple_monitor` at `27,420 MB >= 24,000 MB` (`B8_S2_RUN_RC=143`) during parse.
- **Isolated minimal closure (178 modules, unmodified `module_loader_compat.spl` + `hot_swap_pin.spl`):**
  - `$S2_WO native-build --backend llvm`: timed out at 180s (`P8_NOPROC_BUILD_RC=124`, stalled at HIR `6/178`).
  - `$S2_WO run`: killed by `kill_simple_monitor` at `26,162 MB >= 24,000 MB` (`P8_RUN_NOPROC_RC=143`) while parsing `module_loader_compat.spl`.
- Held honestly at `verification_pending` until a live `S2` execution receipt passes without hitting the RSS guard or HIR timeout.
