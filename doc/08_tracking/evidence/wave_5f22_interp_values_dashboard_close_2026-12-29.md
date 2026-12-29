# Wave 5F-22 Evidence - Native Interpolation Value Formatting and Dashboard Subcommand Closure

- **Date:** 2026-12-29
- **Branch:** `work/fix-hls-extern-dashboard-wave5f22-20261229`
- **Base Commit:** `c592141f6a72615b20a2624fb731b7d5392fb71d`
- **Host:** `linux-x86_64`
- **Seed Binary SHA-256:** `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`
- **Stage-2 Binary SHA-256 (built at `22f83b6c19`, pre-commit):** `a302cade03a41b4d38de11bb560657b0dcc32c20218b193dad566afdb5c65528`

---

## 1. `interpolation_struct_tuple_dict_print_labels_not_values_2026-12-26` (Transitioned to `verification_pending`)

### Root Cause and Pure-Simple MIR Fix (`version_bump_required: 0`)
- Replaced `<Name>` / `<object>` / `<tuple>` / `<dict>` / `<result>` placeholder branches in Pure-Simple MIR lowering across:
  - `src/compiler/50.mir/_MirLoweringExpr/expr_enum_dict_interp_v1.spl`
  - `src/compiler/50.mir/_MirLoweringExpr/expr_string_interp_v1.spl`
  - `src/compiler/50.mir/_MirLoweringExpr/expr_equality_and_boxing_v1.spl`
  - `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`
- Added shared module-local 2-arg render thunks `__record_to_text_<Name>_<hash>(word: i64, depth: i64) -> i64` and depth-tracked enum thunks `__interp_enum_d_<Name>_<hash>(word: i64, depth: i64) -> i64` via private top-level helpers (zero public interface changes; `build-carbon-libs.shs --check-versions` reports `version_bump_required: 0`):
  - Structs and classes format all declared fields in declaration order as `Name(field1: val1, field2: val2)` (ignoring `to_text()` / `to_string()`), decoding boxed `RuntimeValue` fields of generic structs (`Boxed<i64>`, `Boxed<text>`, `Boxed<Pt>`) and 1-field struct `Dict` keys safely.
  - Tuples render `(a, b)`, dicts render `{k: v}`, and Results render `Result::Ok(v)` / `Result::Err(e)` at top level, inside `Option`, inside user enum payloads (including `[Dict<K, Struct>?]`), inside lists, inside dicts, and inside struct/class fields (with plain `debug = false` tuple formatting for `(Unit, i64)` fields).
  - Generic enum thunk keys (`enum_render_instance_key_v1`) recurse accurately via `_interp_type_instance_key_v1` (`native_trait_signature_type_key`) into `Tuple`, `Result`, and `Dict` type arguments so distinct concrete instantiations in the same module (`Hold<(i64, text)>` vs `Hold<(text, i64)>`, `Hold<Result<Pt, text>>` vs `Hold<Result<i64, text>>`, `Hold<Dict<text, Pt>>` vs `Hold<Dict<text, i64>>`) never collide.
  - Enforces a 32-level recursion cap returning `"..."` when `depth >= 32` (and null/nil pointer guard for non-empty records), so 20-level acyclic class chains print in full while direct and indirect cyclic class graphs (self-cycle, list-cycle, direct enum-cycle, `Option<Enum>`, `[Enum]`, `Dict<K, Enum>`, `(i64, Enum)`, and `unit`-wrapped `Enum`) propagate `depth + 1` and terminate cleanly (`RC=0`, no stack overflow) under `mallopt(M_PERTURB, 165)` and `SIMPLE_NATIVE_TEXT_RC=3`.
  - All intermediate strings are allocated fresh and freed immediately after concatenation; `rt_value_to_string` results (`any_raw`) are intentionally marked `fresh_text_temps = false` and copied via `"" + any_raw` (never freeing the unowned return handle, avoiding UAF).

### Verification Receipts (`linux-x86_64`, `SEED` + real compiled LLVM AOT binaries)
| Spec | Mode / Runtime | Result |
|---|---|---|
| `test/01_unit/compiler/50.mir/interpolation_struct_tuple_dict_values_native_spec.spl` | Native LLVM AOT (`M_PERTURB=165`, `SIMPLE_NATIVE_TEXT_RC=3`) | **4/4 PASS** |
| `test/01_unit/compiler/50.mir/optional_interpolation_render_spec.spl` | `SEED` MIR unit | **109/109 PASS** |
| `test/01_unit/compiler/50.mir/print_record_label_prevention_spec.spl` | `SEED` MIR + Native LLVM AOT (`SIMPLE_NATIVE_TEXT_RC=3`) | **5/5 PASS** |
| `test/01_unit/compiler/50.mir/unit_newtype_print_render_spec.spl` | `SEED` MIR + Native LLVM AOT (`SIMPLE_NATIVE_TEXT_RC=3`) | **12/12 PASS** |
| `test/01_unit/compiler/50.mir/optional_tuple_result_nested_list_render_spec.spl` | `SEED` MIR + LLVM IR | **8/8 PASS** |
| `test/01_unit/compiler/mir/exists_check_interpolation_render_spec.spl` | `SEED` MIR unit | **11/11 PASS** |
| `test/01_unit/compiler/mir/result_interp_untyped_and_fallback_spec.spl` | `SEED` MIR unit | **7/7 PASS** |

### Why Status Is `verification_pending` (Not `closed`)
1. The admitted `stage=stage2` pure-Simple binary (`a302cade...`) was built at `22f83b6c19` (prior to this commit) and must be rebuilt with this commit to re-verify native LLVM AOT emission from Stage 2.
2. The Rust bootstrap seed interpreter lane (`compiler_rust`, excluded from this zero-Cargo wave) still needs the 32-level depth cap and deterministic class declaration-order field printing.

---

## 2. `dashboard_cli_refuses_fourteen_documented_subcommands_2026-12-24` (Closed as `wontfix`)

### Rationale Aligned with Merged History
- Commit `db60126147` (2026-12-26, closing `dashboard_guide_describes_removed_commands_2026-12-24`) rewrote `doc/07_guide/app/dashboard.md` to document only `status`, `tables`, `serve`, `gui`, `agents`, and `help` for `src/app/dashboard/main.spl` and explicitly recorded that the 14 historical metrics subcommands were moved to `ormastes/simple-ide` and exit 1 (`Unknown command`).
- Commit `e54ba888df` (2026-12-27, Wave 3D) added an explicit regression test in `test/01_unit/app/dashboard/dashboard_cli_dispatch_spec.spl` verifying rejection of all 14 migrated subcommands (`spipe`, `todos`, `coverage`, `collect`, `export`, `invalidate-cache`, `snapshot`, `notify-test`, `alert-add`, `alert-list`, `alert-remove`, `compare`, `query`, `assistant`).
- Additionally, 5 of the 14 handlers (`run_spipe`, `run_todos`, `run_coverage`, `run_collect`, `run_assistant`) do not exist in `src/app/dashboard/`, and 6 of the remaining legacy helpers (`run_notify_test`, `run_alert_add`, `run_alert_list`, `run_alert_remove`, `run_compare`, `run_query`) are hardcoded mock printers.

### Verification Receipts (`linux-x86_64`)
- `test/01_unit/app/dashboard/dashboard_cli_dispatch_spec.spl`: **6/6 PASS** (`SEED` `bb566853...`, interpreter mode).
- `test/01_unit/app/dashboard/dashboard_guide_alignment_spec.spl`: **3/3 PASS** (`SEED` `bb566853...`, interpreter mode).
- Live Stage-2 interpreter execution (`S2` `a302cade...`): `simple run src/app/dashboard/main.spl export` exited `1` with `error: dashboard: Unknown command: export`.

---

## 3. `stage2_hls_loopback_unbound_externs_2026-12-22` (Left Untouched as `open`)
- Verified `test/01_unit/compiler/backend/interpreter_run_abi_tcp_thread_spec.spl` passes **9/9** on `SEED`. All 26 `rt_io_tcp_*` externs and non-spawning thread helpers are already bound; `rt_thread_spawn_isolated_with_args` remains blocked on `blk_t2_hir_interp_thread_isolation` (multi-module HIR interpreter thread isolation).
