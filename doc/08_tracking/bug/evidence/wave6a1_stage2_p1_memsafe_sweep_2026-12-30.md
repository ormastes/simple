# Wave 6A-1 (Part A) — Genuine Managed Stage-2 P1 & Memory-Safety / Leak / RSS / Alias Closure Sweep (2026-12-30)

## Compiler & Environment Identity

- **Host:** `linux-x86_64`
- **Checkout Base (`origin/release/1.0.0`):** `eadc6195ba7571c6b675c5dac4a64a99423ba24a`
- **Genuine Managed Stage-2 Compiler (`S2`, `stage=stage2`, strict `file -> obj`, officially admitted):**
  - Path: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/simple`
  - Binary SHA256: `a302cade03a41b4d38de11bb560657b0dcc32c20218b193dad566afdb5c65528`
  - Source SHA: `22f83b6c195eea7b55869a98cc67b3d157056a66` (ancestor of checkout base `eadc6195ba`)
  - `stage2-provenance.receipt`: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/stage2-provenance.receipt` (`stage2-provenance: pure-simple`, sha256 `087179d9459bee6e4b8270b5bd61c0a996d616903bae6d9c99d65af67c0d4821`, `source_snapshot_sha256=d48f76e8cdc08f81a23c660f5526199030af6cfb007a9282a15b4d715b8fc0fe`)
  - `stage2-sanity.receipt`: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/stage2-sanity.receipt` (`stage2-sanity: pass`, sha256 `e24c4693dcb0f851d99629c8fc354a9d041ea77c6ad5e9feb37d041e0ee28805`)
- **Fresh Seed (`SEED`, used for spec replay and canonical tracking dry-run):**
  - Path: `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple`
  - Binary SHA256: `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`
- **Execution Guards:** Zero Cargo builds; zero phased HIR/MIR/OBJ flags; `SIMPLE_FILE_WORKERS=1` on all `S2` invocations; sequential execution under `systemd-run --user --scope -p MemoryMax=5G` with `MALLOC_PERTURB_=170` (unit/native probes) or `MemoryMax=8G` (parse RSS / full-repo check / 87-module flat-pool build).

## Summary Table (8 Target Shards)

| # | Bug ID | Severity | Prior Status | Final Status | Summary |
|---|---|---|---|---|---|
| 1 | `text_accum_release_walk_grows_cfg_2026-12-24` | P2 | `verification_pending` | **CLOSED** | `S2` LLVM native verbatim 6-arg `tar_site_reachable` 1000-block CFG invariance PASS (`ok=true max_len=1 bad_edge=0 l2000=1 l2001=1 l3001=0`, `RC=0`); seed specs 15/15 + 2/2 PASS. |
| 2 | `dict_var_copy_interp_copies_native_aliases_2026-12-24` | P2 | `verification_pending` | **CLOSED** | `S2` LLVM native mutable Dict copy/reassignment/global probe PASS (`a=1 b=2 c=77 d=200 g=300 has_extra=false`, `RC=0`); seed specs 4/4 + 3/3 PASS. |
| 3 | `native_closure_index_write_reaches_captured_array_2026-12-22` | P2 | `verification_pending` | **CLOSED** | `S2` native captured var array & dict snapshot PASS on BOTH `--backend llvm` (`a! 6 a:v1? outer=new:99`, `RC=0`) and `--backend cranelift` (`a! 6 a:v1? outer=new:99`, `RC=0`); direct `xs[0] = 9` in closure rejected at HIR (`RC=1`); seed specs 14/14 + 3/3 PASS. |
| 4 | `native_mut_parameter_replacement_keeps_old_block_2026-12-25` | P2 | `verification_pending` | **CLOSED** | `S2` LLVM native ALL 6 RSS modes < 16384 KiB under `M_PERTURB=165 MALLOC_PERTURB_=170 SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1` (`[i64]` 800k `1744`, `[f64]` 200k `1752`, `[text]` 200k `1756`, `Dict` 200k `1756`, `Row` 200k `1900`, `repeat+calls` 200k `1900` KiB, all `RC=0`); alias-safety `alias-safe-ok` (`RC=0`); all 3 `mut_parameter_replaced_*` fixtures PASS; seed specs 3/3 + 2/2 PASS. |
| 5 | `stage2_mir_shard_flat_pool_text_len_minus1_2026_10_22` | P2 | `open` | **HELD `open`** | `S2` LLVM native build of `flat_pool_sanitize_invalid_text.spl` succeeds (`BUILD_RC=0`, 87 modules) but still exits **42** (`RUN_RC=42`, pool not poisoned because native list literal converts unset-env NIL word to empty string `len1=0`); `native_flat_pool_check_freed_element.spl` still prints `freed 1 ok=true len=5` (`RUN_RC=0`). Seed specs pass (1/1, 1/1, 2/2). |
| 6 | `release_stage2_parse_rss_jump_7gb_2026-12-14` | P1 | `verification_pending` | **HELD `verification_pending`** | `--selftest` PASS (`RC=0`); wrapper on `S2` fails `RC=1` (checkout `eadc6195ba` differs from `S2` snapshot `22f83b6c19`). Direct `S2` runs: `copyout` 2/2 PASS (`parse:returned rss_kib=936220 peak_kib=937708 swap_kib=0`) BUT whole-run `PEAK_KIB=2923100` (> 1 GB cap in `phase3:hir`); `xray` hits `PEAK_KIB=6105228` (> 6 GB cap) and FAILS `RC=1` (0/8) on 2 `[W-TYPE-ARRAY-ELEM]` errors in `elf_boot_link.spl:1157,1168`. Historical `fail` receipts kept. |
| 7 | `native_some_of_optional_into_optional_slot_is_address_2026-12-25` | P1 | `verification_pending` | **HELD `verification_pending`** | Positive control `some_of_opt.spl` rejected with `RC=1` `error[E1003] [E-OPTION-INTO-PLAIN] [E-SOME-OF-OPTIONAL] (assignment)` on BOTH `S2 check --no-progress` and `S2 native-build --backend llvm`. Full `S2 check --no-progress src/compiler/30.types/type_infer/inference_expr.spl` lowered 394/394 modules (793.73s, `RSS_KB=6257300`) before aborting `RC=1` in HIR lowering on unrelated `E_ATTR_REQUIRED_UNINIT` (`HirBlock.has` in `src/compiler/20.hir/hir_lowering/statements.spl`), dropping downstream typecheck before `[E-SOME-OF-OPTIONAL]` ran. |
| 8 | `native_module_initializers_sorted_by_name_2026-12-23` | P1 | `closed` | **SKIPPED (`closed`)** | Already `status=closed` on `origin/release/1.0.0`; left untouched. |

## Detailed Probe Measurements

### 1. `text_accum_release_walk_grows_cfg_2026-12-24` — CLOSED

- **Fix in `22f83b6c19`:** `5e425f784d` (ancestor of `22f83b6c19`).
- **Stage-2 Native Probe (`S2`, `stage=stage2`, `--backend llvm`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=170`):**
  - Verbatim 6-argument `tar_site_reachable(succ_of, sites, resets, local_id, block_id, index)` over 1000-block chain (backward + forward queries), 2-node cycle (`2000 <-> 2001`), unreachable island (`3000 -> 3001`), and reset-pruned path (`reset` at block 500).
  - Build: `S1_BUILD_RC=0`.
  - Run: `S1_RUN_RC=0`, stdout `ok=true max_len=1 bad_edge=0 l2000=1 l2001=1 l3001=0`.
- **Fresh Seed Specs (`SEED`, `bb5668539aaa`):**
  - `test/01_unit/compiler/mir/text_accum_release_spec.spl`: `15 total, 15 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/text_accum_release_cfg_invariance_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).

### 2. `dict_var_copy_interp_copies_native_aliases_2026-12-24` — CLOSED

- **Fix in `22f83b6c19`:** `a881deea65` (ancestor of `22f83b6c19`).
- **Stage-2 Native Probe (`S2`, `stage=stage2`, `--backend llvm`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=170`):**
  - Probe covering `var b = a` mutation + extra key insertion, `c = a` local reassignment, `var d = g_dict`, and `g_dict = a` global reassignment.
  - Build: `S2_BUILD_RC=0`.
  - Run: `S2_RUN_RC=0`, stdout `a=1 b=2 c=77 d=200 g=300 has_extra=false`.
- **Fresh Seed Specs (`SEED`, `bb5668539aaa`):**
  - `test/01_unit/compiler/mir/dict_var_copy_native_spec.spl`: `4 total, 4 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/closure_capture_array_dict_snapshot_spec.spl`: `3 total, 3 passed, 0 failed` (`RC=0`).

### 3. `native_closure_index_write_reaches_captured_array_2026-12-22` — CLOSED

- **Fix in `22f83b6c19`:** `a881deea65` (ancestor of `22f83b6c19`).
- **Stage-2 Native Probes (`S2`, `stage=stage2`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=170`):**
  - Captured var array (`[text]`, `[i64]`) + escaping closure capturing var array and var dict:
    - `--backend llvm`: `S3_LLVM_BUILD_RC=0`, `S3_LLVM_RUN_RC=0`, stdout `a! 6 a:v1? outer=new:99`.
    - `--backend cranelift`: `S3_CL_BUILD_RC=0`, `S3_CL_RUN_RC=0`, stdout `a! 6 a:v1? outer=new:99`.
  - Direct capture-write probe (`xs[0] = 9` inside closure):
    - `--backend llvm`: `S3_REJ_BUILD_RC=1`, HIR error `cannot assign to captured variable xs inside a closure (line 4): closures capture enclosing locals by value and are read-only`.
- **Fresh Seed Specs (`SEED`, `bb5668539aaa`):**
  - `test/01_unit/compiler/20.hir/closure_captured_write_spec.spl`: `14 total, 14 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/closure_capture_array_dict_snapshot_spec.spl`: `3 total, 3 passed, 0 failed` (`RC=0`).

### 4. `native_mut_parameter_replacement_keeps_old_block_2026-12-25` — CLOSED

- **Fixes in `22f83b6c19`:** `743b2edc07` and `ac0ea7b0df` (both ancestors of `22f83b6c19`).
- **Stage-2 Native RSS Probes (`S2`, `stage=stage2`, `--backend llvm`, `M_PERTURB=165 MALLOC_PERTURB_=170 SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1`, budget `< 16384 KiB`):**
  - Build: `S4_RSS_BUILD_RC=0`.
  - Mode 1 (`[i64]`, 800,000 iters): `mode=1_i64_800k ok=true hwm=1744`, `RSS_KB=1692`, `RC=0`.
  - Mode 2 (`[f64]`, 200,000 iters): `mode=2_f64_200k ok=true hwm=1752`, `RSS_KB=1688`, `RC=0` (repaired from prior `25592 KiB` regression).
  - Mode 3 (`[text]`, 200,000 iters): `mode=3_text_200k ok=true hwm=1756`, `RSS_KB=1692`, `RC=0`.
  - Mode 4 (`Dict<text, text>`, 200,000 iters): `mode=4_dict_200k ok=true hwm=1756`, `RSS_KB=1688`, `RC=0`.
  - Mode 5 (`Row`, 200,000 iters): `mode=5_row_200k ok=true hwm=1900`, `RSS_KB=1948`, `RC=0`.
  - Mode 6 (`repeat+calls`, 200,000 iters): `mode=6_repeat_calls_200k ok=true hwm=1900`, `RSS_KB=1944`, `RC=0`.
- **Stage-2 Native Alias-Safety & Caller-Visibility Probes (`S2`, `stage=stage2`, `--backend llvm`, hardened):**
  - Verbatim 7-case `ALIAS_SAFETY_PROGRAM` (incl. `[f64]` aliased var + keep copy + repeated fresh overwrites + unit/newtype + globals + self-replacement): `S4_ALIAS_BUILD_RC=0`, `S4_ALIAS_RUN_RC=0`, stdout `alias-safe-ok`.
  - `test/fixtures/repro/rel100_c21f/mut_parameter_replaced_whole.spl`: `BUILD_RC=0`, `RUN_RC=0`, stdout matches `HOLDERS` verbatim (`dict holders: in the function a1,, at the caller a1,`, `record holders: in the function old1,1,, at the caller old1,`, `list holders: in the function 1,2,|7,, at the caller 1,2,`).
  - `test/fixtures/repro/rel100_c21f/mut_parameter_list_sum.spl`: `BUILD_RC=0`, `RUN_RC=0`, stdout empty.
  - `test/fixtures/repro/rel100_c21f/mut_parameter_replaced_owned.spl`: `BUILD_RC=0`, `RUN_RC=0`, stdout `done`.
- **Fresh Seed Specs (`SEED`, `bb5668539aaa`):**
  - `test/01_unit/compiler/mir/mut_parameter_replaced_native_spec.spl`: `3 total, 3 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/mut_parameter_replacement_leak_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).

### 5. `stage2_mir_shard_flat_pool_text_len_minus1_2026_10_22` — HELD (`open`)

- **Stage-2 Native Probes (`S2`, `stage=stage2`, `--backend llvm`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=170`):**
  - `test/fixtures/compiler/flat_pool_sanitize_invalid_text.spl` (87 modules, `MemoryMax=8G`): `S5A_BUILD_RC=0`, **`S5A_RUN_RC=42`** (pool not poisoned because native list literal `["valid", invalid, "x"]` stores the unset-env NIL word as an empty text handle of length 0 rather than an invalid handle).
  - `test/fixtures/repro/rel100_c21f/native_flat_pool_check_absent_element.spl`: `S5_ABSENT_BUILD_RC=0`, `S5_ABSENT_RUN_RC=0`, stdout `scalar len=-1`, `literal n=3 len1=0`, `pushed n=3 len1=0`.
  - `test/fixtures/repro/rel100_c21f/native_flat_pool_check_freed_element.spl`: `S5_FREED_BUILD_RC=0`, `S5_FREED_RUN_RC=0`, stdout `freed 1 ok=true len=5`, `reused 1 ok=true len=5` (direct `for v in xs: rt_string_len(v)` still reads via `rt_interp_cstr`).
- **Fresh Seed Specs (`SEED`, `bb5668539aaa`):**
  - `test/01_unit/compiler/frontend/flat_pool_invalid_text_guard_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/frontend/flat_pool_native_list_element_check_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/frontend/flat_pool_text_len_workaround_retired_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
- **Verdict:** Honestly kept `open` because the Stage-2 native build of `flat_pool_sanitize_invalid_text.spl` still exits 42 and `native_flat_pool_check_freed_element.spl` still reports `ok=true len=5`.

### 6. `release_stage2_parse_rss_jump_7gb_2026-12-14` — HELD (`verification_pending`)

- **Gate Script (`scripts/check/check-stage2-parse-rss.shs`, `MemoryMax=8G`):**
  - `--selftest`: `PASS Stage 2 parse RSS measurement controls` (`S6_SELFTEST_RC=0`).
  - Full wrapper `sh scripts/check/check-stage2-parse-rss.shs "$S2"`: `FAIL Stage 2 producer admission or source snapshot mismatch` (`S6_WRAPPER_RC=1`, because checkout HEAD `eadc6195ba` has commits past `S2` snapshot `22f83b6c19`).
- **Direct Stage-2 Measurements (`S2`, `stage=stage2`, `SIMPLE_PHASE_RSS=1 SIMPLE_COMPILER_PHASE_PROFILE=1`, `MemoryMax=8G`):**
  - `test/01_unit/compiler/backend/interpreter_mut_param_copyout_direct_spec.spl`: `2/2 PASS` (`RC=0`, `simple-bdd-v1 2 0`), `process_ops.spl` parse `peak_kib=618392`, `phase2:parse:returned ok=true errors=0 rss_kib=936220 peak_kib=937708 swap_kib=0`, **BUT** `phase3:hir` / whole-run `PEAK_KIB=2923100` (2.79 GiB, exceeds `1,000,000,000` bytes / `976,562` KiB limit).
  - `test/01_unit/compiler/backend/macho_internal_linker_darwin_flags_xray_spec.spl`: `process_ops.spl` parse `peak_kib=788240`, `phase2:parse:returned ok=true errors=0 rss_kib=2119224 peak_kib=2121876 swap_kib=0`, **BUT** `phase3:hir` hits `PEAK_KIB=6105228` (5.82 GiB, exceeds `6,000,000,000` bytes / `5,859,375` KiB limit) and FAILS `RC=1` (0/8 executed) with 2 `[W-TYPE-ARRAY-ELEM]` errors in `compiler.backend.linker.elf.elf_boot_link:1157:39,1168:16`.
- **Verdict:** Honestly held `verification_pending`; historical pre-fix `fail` receipts kept (NOT marked `stale`).

### 7. `native_some_of_optional_into_optional_slot_is_address_2026-12-25` — HELD (`verification_pending`)

- **Stage-2 Positive Control (`S2`, `stage=stage2`, `some_of_opt.spl`):**
  - `S2 check --no-progress`: `S7_POS_CHECK_RC=1`, emits `error[E1003] [E-OPTION-INTO-PLAIN] [E-SOME-OF-OPTIONAL] (assignment)`.
  - `S2 native-build --backend llvm`: `S7_POS_BUILD_RC=1`, emits `error[E1003] [E-OPTION-INTO-PLAIN] [E-SOME-OF-OPTIONAL] (assignment)`.
- **Stage-2 Full-Repo Check (`S2 check --no-progress src/compiler/30.types/type_infer/inference_expr.spl`, `MemoryMax=8G`, `timeout 1200`):**
  - Lowered all 394/394 HIR modules in `793.73s` (`RSS_KB=6257300`), then exited `RC=1` at the end of Phase 3 HIR lowering due to unrelated `E_ATTR_REQUIRED_UNINIT: required field compiler.hir.hir_definitions.HirBlock.has is not initialized at this construction; it declares no default` in `src/compiler/20.hir/hir_lowering/statements.spl`.
  - Because `[collect-all]` dropped downstream passes after poisoning `compiler.hir.hir_lowering.statements`, the typecheck pass (`note_some_of_optional_v1`) did not execute on the 394-module closure.
- **Verdict:** Honestly held `verification_pending` (`blk_full_repo_check` remains active until `statements.spl` HIR lowering clears so Stage-2 typecheck actually completes over the closure with 0 false `[E-SOME-OF-OPTIONAL]` hits).

### 8. `native_module_initializers_sorted_by_name_2026-12-23` — SKIPPED

- Verified `status=closed` already present on `origin/release/1.0.0` (`eadc6195ba`). Left untouched.
