# Wave P Lane 2 — HIR Phase-Memo Staged-Cache Closure, Native `[i64]` Dense Read Inlining, and Disjoint-Callee `val m = xs[i]` Copy Elision (2027-01-02)

## Environment & Binaries
- **Lane / Branch:** `rel100-wP-lane2` (`work/rel100-wP-lane2-i64-read-val-copy-memo`)
- **Base:** `origin/release/1.0.0` (`f72882f35e`)
- **Worktree:** `/home/yoon/dev/wt-rel100-wA-lane2`
- **Host:** `linux_x86_64`
- **Admitted Stage-2 LLVM Binary (`S2_WM2`):** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wM2_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `source_sha`: `f93d6ac92b`
  - `candidate_sha256`: `e4579aced2c94bd78b0129a45d5aa2fc8297fd2c553fde1c38a66a456f6d5a07`
- **Worktree Bootstrap Seed (compiler unit specs & LLVM IR validation):** `build/stage2_wBC_out/rust-cargo-target-e08db560b6d2/x86_64-unknown-linux-gnu/bootstrap/simple`
  - `sha256`: `e05313fa8b9261b99d22abbb0bbc2fe1d2da55a1eac21d9bcb7ccf53d3209d51`

---

## Summary of Targets

| # | Bug ID | Sev | Component | Status Transition | Summary |
|---|---|---|---|---|---|
| 1 | `hir_phase_memo_promotes_array_copies_2027-01-02` | P1 | `compiler.hir` | `open -> closed` (`allowed_common_global`) | Verified fix commits `209f26a89a` and `286383e3a7` are ancestors of admitted `S2_WM2` (`f93d6ac92b`), live-compiled and ran `test/fixtures/compiler/phase_memo_staged_cache/main.spl` with `S2_WM2 native-build --backend llvm` (`staged cache survived its scope`, `EXIT=0`), and added distinct prevention spec `phase_memo_staged_cache_prevention_spec.spl` (3/3 PASS). |
| 2 | `native_i64_array_field_read_is_not_inlined_2027_01_02` | P3 | `compiler.codegen` | `open -> verification_pending` (`blk_wP_lane2_stage2_rebuild_i64_read`) | Added private `alwaysinline` dense LLVM fast-path helpers `@simple.dense.array_get`, `@simple.dense.value_as_int_wide`, and `@simple.dense.i64_at` in `asm_constraints_helpers.spl` and routed Runtime calls in `core_codegen.spl` symmetrically with `@simple.dense.f64_at`. |
| 3 | `native_val_record_copied_before_harmless_call_2027-01-02` | P3 | `compiler.mir` | `open -> verification_pending` (`blk_wP_lane2_stage2_rebuild_val_copy`) | Added sound type/field-disjoint transitive callee-write analyzer `rsf_call_leaves_layout_alone_v1` in `struct_refill_v2.spl` (modeled after seed `call_writes.rs`) and wired it into `rsf_reads_end_before_writes_v1` so `val c = h.bump()` no longer forces a deep copy of `val m = xs[i]`. |

---

## 1. `hir_phase_memo_promotes_array_copies_2027-01-02` (`open -> closed`)

### Verification Evidence
- **Git ancestry against admitted `S2_WM2` (`f93d6ac92b`):**
  - `git merge-base --is-ancestor 209f26a89a f93d6ac92b` -> **TRUE** (`fix(hir): promote the module caches' own arrays, not copies of them`)
  - `git merge-base --is-ancestor 286383e3a7 f93d6ac92b` -> **TRUE** (`fix(mir,hir): preserve staged cache pointer identity in pure-Simple MIR (#22937)`)
- **Live `S2_WM2` native execution:**
  - Built `test/fixtures/compiler/phase_memo_staged_cache/main.spl` with `S2_WM2 native-build --backend llvm --source src/compiler --source src/lib --source test/fixtures/compiler/phase_memo_staged_cache --entry-closure --threads 4` (157 modules, 137 objects).
  - Executed native binary: stdout = `staged cache survived its scope`, `EXIT=0`.
- **Distinct prevention spec:**
  - Added `test/01_unit/compiler/hir/phase_memo_staged_cache_prevention_spec.spl`: verifies all four staged caches (`surface`, `msri`, `priv_base`, `priv_dir`) in `phase_memo_ownership.spl` and all four callers (`module_lowering.spl`, `module_surface_registry_index.spl`, `module_import_resolution.spl`) pass `[HirPhaseMemoRoot]` values rather than bare arrays, plus live scope staging/clearing checks -> **3/3 PASS** live on `S2_WM2 run` (`f93d6ac92b`) and **3/3 PASS** on seed.
- **Closure:** Closed as `allowed_common_global` with `reproducer=test/01_unit/compiler/hir/phase_memo_staged_cache_native_spec.spl` and `prevention=test/01_unit/compiler/hir/phase_memo_staged_cache_prevention_spec.spl`.

---

## 2. `native_i64_array_field_read_is_not_inlined_2027_01_02` (`open -> verification_pending`)

### Root Cause
- `MirToLlvm` (`src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl` & `core_codegen.spl`) emitted `alwaysinline` dense array fast paths for `f64_at`, `f64_set`, `u8_at`, `u64_at`, `u64_set`, `u32_at`, `array_len`, and `bytes_u{32,64}_le_at`, but left `@rt_array_get`, `@rt_value_as_int_wide`, and `@rt_typed_words_i64_at` as out-of-line runtime calls on every loop iteration.

### Fix
- `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl`:
  - Declared and registered `rt_typed_words_i64_at(ptr, i64) -> i64` and `rt_value_as_int_wide(i64) -> i64`.
  - On hosted 64-bit targets (`linux`/`windows`/`macos`/`freebsd`, `x86_64`/`aarch64`) when `not debug_info` and runtime provider does not own the symbol, emitted private `alwaysinline nounwind willreturn` helpers:
    - `@simple.dense.array_get`: validates heap tag (`tag == 1`), low-address guard (`>= 4096`), `kind == 2`, flags exclusion (`(flags & -120) == 0`, excluding `BYTES` 0x08 and `F64_PACKED` 0x80), non-negative `len`, negative-index wrapping, unsigned bounds check, and non-null `data` pointer, then loads `i64` directly from `dp[nidx]` with `cold @rt_array_get` fallback.
    - `@simple.dense.value_as_int_wide`: fast-paths non-heap values (`(val & 7) != 1`) with `ashr i64 %val, 3`, falling back to `cold @rt_value_as_int_wide` for heap-tagged wide ints, units, and heterogeneous values.
    - `@simple.dense.i64_at`: validates plain tagged (`(flags & -104) == 0`) or `U64_PACKED` (`16`) arrays with `ashr 3` for inline tagged ints and `cold @rt_typed_words_i64_at` fallback.
- `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`:
  - Routed `MirCallOrigin.Runtime` calls to `@rt_array_get`, `@rt_value_as_int_wide`, and `@rt_typed_words_i64_at` through `@simple.dense.array_get`, `@simple.dense.value_as_int_wide`, and `@simple.dense.i64_at` when defined.

### Verification Evidence
- `opt -O2` + `llc -O2` (LLVM 23) verification of emitted IR: **PASS (`LLVM_VERIFY_AND_CODEGEN_OK`)**.
- `test/01_unit/compiler/70.backend/native_i64_array_field_read_inline_repro_spec.spl`: **2/2 PASS** (`x86_64` + `aarch64` IR routing + live positive/negative/zero/wide/negative-index/empty `[i64]` field semantics).
- `test/01_unit/compiler/70.backend/native_i64_array_field_read_inline_prevention_spec.spl`: **5/5 PASS** (all tag/kind/flags/bounds/null/heap-fallback guards + baremetal/provider-owned/debug-info omission).
- `test/01_unit/compiler/70.backend/runtime_provider_declarations_spec.spl`: **6/6 PASS**.
- `test/01_unit/compiler/50.mir/packed_f64_array_lane_spec.spl`: **18/18 PASS**.
- `test/01_unit/compiler/50.mir/inline_typed_bytes_load_spec.spl`: **8/8 PASS**.
- `test/01_unit/compiler/50.mir/stage2_workaround_shapes_current_source_spec.spl`: **5/5 PASS**.

---

## 3. `native_val_record_copied_before_harmless_call_2027-01-02` (`open -> verification_pending`)

### Root Cause
- `rsf_reads_end_before_writes_v1` (`src/compiler/50.mir/_MirLowering/struct_refill_v2.spl`) rejected every `Call` and `MethodCall` occurring before the last scalar read of `val m = xs[i]`, so a benign call like `val c = h.bump()` (which only mutates a primitive `i64` field on `H`) forced a deep copy of `m`.

### Fix
- `src/compiler/50.mir/_MirLowering/struct_refill_v2.spl`:
  - Added sound type/field-disjoint transitive callee-write analysis (`rsf_disjoint_type_key_v1`, `rsf_collect_watched_types_v1`, `rsf_type_may_hold_watched_v1`, `rsf_disjoint_fn_eligible_v1`, `rsf_disjoint_resolve_method_v1`, `rsf_disjoint_expr_type_v1`, `rsf_disjoint_check_assign_target_v1`, `rsf_disjoint_builtin_method_ok_v1`, `rsf_call_leaves_layout_alone_v1`) modeled after `call_writes.rs`.
  - Computes the canonical watched type set for `layout` and every nested field type reachable from it, verifies every direct and transitive write targets a non-watched owner and a slot type that cannot transitively hold any watched type, verifies the return type cannot hold any watched type, allows `me` instance methods and disjoint container mutators on unrelated types, and fails closed on writes to watched records/nested structs, containers holding watched types, holders containing those containers, `Any`/unknown/generic/trait/extern/indirect/AOP/cross-module calls.
  - Wired `rsf_call_leaves_layout_alone_v1` into `rsf_reads_end_before_writes_v1` (along with scalar `Binary`/`Unary` descent).

### Verification Evidence
- `test/01_unit/compiler/mir/val_record_harmless_call_no_copy_repro_spec.spl`: **1/1 PASS** (7/7 `cheap_*` shapes — `h.bump()`, field read + `h.bump()`, `h.bump() * 10 + m.f`, transitive `h.bump_twice()`, free-fn wrapper, named-arg `h.bump()`, unrelated `[i64]` list push — all build 0 records).
- `test/01_unit/compiler/mir/val_record_harmless_call_no_copy_prevention_spec.spl`: **1/1 PASS** (12/12 `copy_*` aliasing/mutation/unknown shapes — `poke`, `drop`, `clear_xs`, `push_p`, `give`, nested `Inner` write, `Any` write, outer holder replacement, transitive evil, extern call, same-record `me` method, indirect callback — all keep the copy).
- `test/01_unit/compiler/mir/val_record_read_before_write_spec.spl`: **3/3 PASS** (including native binary output verification).

---

## Carbon Pack Version Bumps & Mandatory Gates
- `config/build/carbon_lib_packs.sdn`: bumped `compiler_codegen` (`2.147.1 -> 2.147.2`, patch — body-only LLVM dense helpers) and `compiler_mir` (`2.328.0 -> 2.329.0`, minor — new `MirLowering` disjoint-callee methods) and resealed via `scripts/check/reseal-sdn-crc32.shs`.
- All 8 mandatory gates and exact-head Carbon review verified PASS before PR merge.
