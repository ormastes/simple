# Lane W3-NATIVE-FREE-LEAKS-P2 Evidence Receipt (2026-12-27)

- **Lane:** `W3-NATIVE-FREE-LEAKS-P2`
- **Branch:** `work/rel100-w3-native-free-p2-20261227` (base `origin/release/1.0.0` @ `d236c2705b`)
- **Host / Environment:** `linux_x86_64`
- **Scope:** Audit, evaluate safe fixability under M6 (`doc/03_plan/compiler/memory_model/unified_memory_model_plan.md`) and transient-scope checkpoint isolation (PR #21463, `ac1db67ef9`), and verify 3 open Wave-3 pure-Simple MIR memory-reclamation P2 bugs in `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` without editing canonical bug shards (`doc/08_tracking/bug/bug_db.sdn` / `doc/08_tracking/bug/db/*.sdn` — single-writer rule):
  1. `native_local_dict_never_freed_2026-12-24`
  2. `native_local_class_instance_never_freed_2026-12-24`
  3. `native_replaced_record_local_never_freed_2026-12-25`
- **Tooling:**
  - Seed interpreter / unit spec harness: `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test --mode=interpreter --no-db`
  - Live native AOT LLVM lowering + clang link + glibc `mallopt(M_PERTURB, 165)` execution with real AOT release passes (`driver_mir_release_passes(CompileMode.Aot, "llvm")`: `free_param_struct_copies=true`, `free_returned_structs=true`, `free_literal_object_locals=false`)
  - C runtime selfcheck (`clang`): `src/runtime/test/rt_dict_free_deep_selfcheck.c`
- **Source / Shard Edits Made:** None to `src/**`, `config/build/carbon_lib_packs.sdn`, `doc/08_tracking/bug/bug_db.sdn`, or `doc/08_tracking/bug/db/*.sdn`. All 3 bugs are governed by the explicit **2026-12-24 Fable ruling** (*"Released by general reference counting (Fable ruling 2026-12-24: not by another shape list of the default mode)"*) and **M6** (`unified_memory_model_plan.md` §2/§3/§6/§7/§8 OD2), and adding default-mode shape-list frees in `returned_struct_free_v1.spl` would violate both that ruling and runtime/aliasing invariants (detailed per bug below).

---

## Summary Table

| Bug ID | Audit Finding on `release/1.0.0` (`d236c2705b`) | Code Fixed in This PR | Remaining Blocker | Recommended Disposition |
|---|---|---|---|---|
| `native_local_dict_never_freed_2026-12-24` | Confirmed live AOT LLVM leak: `dict_literal.spl` (200,000 rounds) emits `0` `rt_free`/`rt_dict_free_deep` calls and grows RSS by **`+85,308 KB`** (~437 B/iter; empty baseline `+44 KB`). Beyond the explicit Fable 2026-12-24 ruling prohibiting another default-mode shape list, `runtime_native.c:12504-12534` deliberately has no shallow `rt_dict_free` and `rt_dict_free_deep` **refuses dicts with interned/short-cache string keys** (like `"a"` in `dict_literal.spl`, proven by `rt_dict_free_deep_selfcheck.c` Case 3), while `rt_rc_share_fresh_value` (`runtime_native.c:13318`) and `rc_retain_v1.spl` do not yet accept `RT_VALUE_HEAP_DICT`. | None (held per Fable ruling 2026-12-24 & M6) | `blk_open` stands: general reference counting (`rt_rc_share_fresh_value` + `rc_retain_v1.spl` for `RT_VALUE_HEAP_DICT`) or M6 `Drop` lowering with safe key-ownership handling. | **`STAYS BLOCKED`** |
| `native_local_class_instance_never_freed_2026-12-24` | Confirmed live AOT LLVM leak: `class_instance.spl` (200,000 rounds) emits `0` `rt_free` calls and grows RSS by **`+14,500 KB`** (~74 B/iter). `returned_struct_free_v1.spl:1610-1678` excludes `SymbolKind.Class` from AOT `free_returned_structs`; the todo-611 object-borrow pass (`compute_object_borrow_summaries_v1`, `:6494`) is gated strictly to Cranelift JIT (`driver_mir_frees_literal_object_locals`, `driver_mir_target.spl:40-46`, pinned `false` for AOT by `native_helper_release_passes_native_spec.spl:29`) and is mutually exclusive with `literal_struct_releases` (`returned_struct_free_v1.spl:2626`). Under `unified_memory_model_plan.md` §2 Rule 3 / §8 OD2 / M6, classes are shared counted references requiring runtime RC headers (`runtime_native.c:12540,13318` cannot identify raw `rt_alloc` class blocks). | None (held per Fable ruling 2026-12-24 & M6 OD2) | `blk_open` stands: M6 counted class runtime ownership (typed heap headers + `rt_rc_*` + `rc_retain_v1.spl` class holder counting). | **`STAYS BLOCKED`** |
| `native_replaced_record_local_never_freed_2026-12-25` | **Closed the shard's unmeasured gap** (*"The struct loops were not repeated with the passes on"*): measured all 5 reproducer shapes live with real AOT LLVM release passes ON (`free_param_struct_copies` + `free_returned_structs`). Site-J param-copy frees ALREADY eliminate the extra argument-copy leaks (`bug3_struct_make` drops 2x->1x with `rt_free=1` in `bump`; `bug3_struct_add` drops 4x->1x with `rt_free=2` in `__add__`). Every one of the 5 shapes now leaks **exactly 1 replaced local per iteration** (`+14,484` to `+14,492 KB` per 200,000 rounds = ~74 B/iter; control non-reassigned `val r = Dist(value: i)` is flat at `+60 KB`). `returned_struct_free_v1.spl:2722,5649` intentionally pass `allow_overwrite=false` (`f_reassigned == ""` pinned in `returned_struct_free_let_verdicts_spec.spl:385`), `unit` types are excluded (`:1625,:1670`) and alias across params/returns (`function_lowering.spl:1327,1743`), and shard line 3 explicitly places this row in the same family as the 2026-12-24 Fable ruling. | None (held per Fable ruling 2026-12-24 & M6; unmeasured struct-loop gap empirically closed) | Record `blk_open` aligning with `native_local_class_instance_never_freed_2026-12-24`: M6 real `Drop`/overwrite release (coordinated with unit/struct value-ownership rules & `native_record_element_binding_shares_2026-12-23`), not another default-mode shape list in `returned_struct_free_v1.spl`. | **`STAYS BLOCKED`** |

---

## Live AOT LLVM Empirical Probe Matrix (200,000 Rounds, `driver_mir_release_passes` ON)

Every probe was lowered with this worktree's pure-Simple compiler using `driver_mir_release_passes(CompileMode.Aot, "llvm")` (`free_param_struct_copies=true`, `free_returned_structs=true`, `free_literal_object_locals=false`), compiled via `MirToLlvm` + `clang -O1`, linked against `src/runtime/runtime_native.c` with glibc `mallopt(M_PERTURB, 165)`, and executed directly on `linux_x86_64`:

| Probe | Bug / Role | MIR `rt_free` (non-helper fns) | MIR `rt_dict_free_deep` | Exit Code | Output / Checksum | RSS Delta (200k rounds) | Approx. Bytes / Iter |
|---|---|---:|---:|---:|---|---:|---:|
| `empty` | Empty loop baseline | 0 | 0 | 0 | `sum=19999900000` | `+44 KB` | ~0 B |
| `ctrl_struct_let` | Control: `val r = Dist(value: i); t += r.value` (proves release passes active) | 1 (`main`) | 0 | 0 | `sum=19999900000` | **`+60 KB`** | **~0 B (flat)** |
| `bug1_dict` | Bug 1: `val d: Dict<text, i64> = {"a": i}; t += d["a"]` | 0 | 0 | 0 | `sum=19999900000` | **`+85,308 KB`** | **~437 B** |
| `bug2_class` | Bug 2: `val c = make(i); t += c.twice()` (`Counter` class) | 0 | 0 | 0 | `sum=39999800000` | **`+14,500 KB`** | **~74 B** |
| `bug3_struct_ctor` | Bug 3a: `r = Dist(value: r.value + 1)` (`struct Dist`) | 0 | 0 | 0 | `val=200000` | **`+14,488 KB`** | **~74 B** |
| `bug3_struct_make` | Bug 3b: `r = bump(r)` (`struct Dist`, release passes ON) | 1 (`bump` param) | 0 | 0 | `val=200000` | **`+14,484 KB`** | **~74 B (1x, down from 2x)** |
| `bug3_struct_add` | Bug 3c: `sum = sum + one` (`struct Dist.__add__`, release passes ON) | 2 (`__add__` params) | 0 | 0 | `val=200000` | **`+14,492 KB`** | **~74 B (1x, down from 4x)** |
| `bug3_unit_add` | Bug 3d: `sum = sum + one` (`unit UDist: i64`, release passes ON) | 0 | 0 | 0 | `val=200000` | **`+14,484 KB`** | **~74 B** |
| `bug3_unit_make` | Bug 3e: `r = bump_u(r)` (`unit UDist: i64`, release passes ON) | 0 | 0 | 0 | `val=200000` | **`+14,488 KB`** | **~74 B** |

---

## Detailed Audit Per Bug

### 1. `native_local_dict_never_freed_2026-12-24`

- **Canonical Shard:** `doc/08_tracking/bug/db/native_local_dict_never_freed_2026-12-24.sdn` (`P2`, `open`)
- **Reproducer:** `test/fixtures/compiler/dropped_shapes/dict_literal.spl` (`val d: Dict<text, i64> = {"a": i}; t = t + d["a"]`)
- **Explicit Policy Blocker (`blk_open`):**
  > `Released by general reference counting (Fable ruling 2026-12-24: not by another shape list of the default mode)`
- **Source & Runtime Audit:**
  1. `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` has no dictionary release scan or emission — deliberately per the 2026-12-24 Fable ruling.
  2. `src/runtime/runtime_native.c:12504-12534` (`rt_dict_free_deep`) deliberately provides **no shallow `rt_dict_free`**, and its all-or-nothing classifier classifies dict keys identically to values: **any dict containing an interned or short-cache string key is refused (`returns 0`, freeing nothing)** so process-wide string tables cannot be corrupted. Because `dict_literal.spl` keys on the short literal `"a"` (and `forms.spl` keys on `"one"`), emitting a default-mode `rt_dict_free_deep(d)` at scope exit would refuse and still leak 100% of iterations.
     - Empirically verified via `src/runtime/test/rt_dict_free_deep_selfcheck.c` (compiled with `clang -O1`, **10/10 cases, 0 failures**), specifically Case 3 (`"dict with an interned KEY refuses"`, `"refusal freed NOTHING -- registry unchanged"`).
  3. `src/runtime/runtime_native.c:13315-13328` (`rt_rc_share_fresh_value`) currently accepts only `RT_VALUE_HEAP_STRING`, `RT_VALUE_HEAP_ARRAY`, and private `RT_VALUE_HEAP_ENUM` boxes — **`RT_VALUE_HEAP_DICT` is rejected**.
  4. `src/compiler/50.mir/array_move/rc_retain_v1.spl:199-265` (Stage 3 `SIMPLE_NATIVE_TEXT_RC=3`) counts only `text` and arrays (`RCS_FRESH_FNS_V3` does not include dict allocation, and `rt_dict_set`/`rt_dict_remove` are not RC-instrumented).
  5. `doc/03_plan/compiler/memory_model/unified_memory_model_plan.md` §3 & §7 (M6): dict reclamation belongs to M6 real `Drop` / RC lowering, not another shape list in `returned_struct_free_v1.spl`.
- **Passing Existing `_spec.spl` Paths (`>= 2` distinct):**
  - `test/01_unit/compiler/50.mir/returned_struct_free_let_verdicts_spec.spl` — **13/13 PASS**
  - `test/01_unit/compiler/50.mir/rc_stage3_fresh_and_borrowing_text_spec.spl` — **5/5 PASS**
  - `test/01_unit/compiler/50.mir/mir_fn_scope_checkpoint_spec.spl` — **5/5 PASS** (PR #21463 transient-scope checkpoint isolation)
  - Plus C runtime selfcheck: `src/runtime/test/rt_dict_free_deep_selfcheck.c` — **PASS (0 failures)**
- **Recommended Disposition:** **`STAYS BLOCKED`** (keep `blk_open`: general reference counting / M6 dict support in `rt_rc_share_fresh_value` + `rc_retain_v1.spl` or M6 `Drop` lowering).

---

### 2. `native_local_class_instance_never_freed_2026-12-24`

- **Canonical Shard:** `doc/08_tracking/bug/db/native_local_class_instance_never_freed_2026-12-24.sdn` (`P2`, `open`)
- **Reproducer:** `test/fixtures/compiler/dropped_shapes/class_instance.spl` (`val c = make(i); t = t + c.twice()`)
- **Explicit Policy Blocker (`blk_open`):**
  > `Released by general reference counting (Fable ruling 2026-12-24: not by another shape list of the default mode)`
- **Source & Runtime Audit:**
  1. `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl:1610-1678`: `rsf_value_struct_layout_key_v1` and `rsf_fresh_ctor_layout_key_v1` strictly require `s.kind == SymbolKind.Struct` and reject `class_type_names`, excluding classes from AOT LLVM `free_returned_structs`.
  2. `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl:6494-7340` (`compute_object_borrow_summaries_v1`, `scan_object_release_let_v1`) implements whole-module object borrow/factory release, **gated exclusively by `self.free_literal_object_locals`**.
  3. `src/compiler/80.driver/driver_mir_target.spl:40-46` enables `free_literal_object_locals` **only** on Cranelift JIT (`options.mode == "jit" and installed_k1_jit_lane_name_v1() == "cranelift"`) and keeps it `false` on AOT LLVM (explicitly pinned by `test/01_unit/compiler/mir/native_helper_release_passes_native_spec.spl:29` and `k1_jit_literal_object_release_exec_spec.spl:135`).
  4. Turning `free_literal_object_locals` on for AOT LLVM would also **disable AOT struct-literal and array frees** because `returned_struct_free_v1.spl:2626` sets `self.literal_struct_releases = not self.free_literal_object_locals` and `:5589` sets `scan_arrays = scan_struct_literals`.
  5. Under `doc/03_plan/compiler/memory_model/unified_memory_model_plan.md` §2 Rule 3, §3, §7 (M6), §8 (OD2): **classes have shared, counted reference semantics** (`var c2 = c1` shares identity). Reclaiming them safely in AOT native code requires M6 non-atomic RC with identifiable heap headers (today `rt_alloc` class blocks are untyped raw pointers that `runtime_native.c:12540` and `:13318` cannot identify or count, and outer-block `rt_free` on classes holding fields like `Counter(name: "s", items: [])` in `forms.spl` still leaks owned fields or risks UAF across aliased references/methods).
- **Side Finding (Pre-Existing Visibility Break in `mir_lowering_types.spl`, Untouched in This PR):**
  - During audit execution of the Cranelift JIT object-release specs, `test/01_unit/compiler/50.mir/literal_object_local_release_spec.spl` (1/16 PASS, 15 FAIL) and `test/01_unit/compiler/50.mir/object_lend_factory_release_spec.spl` (2/24 PASS, 22 FAIL) failed on `release/1.0.0` baseline with:
    `semantic: private fn text_map_without of module .../src/compiler/50.mir/mir_lowering_types.spl is not visible to .../returned_struct_free_v1.spl`
    (`mir_lowering_types.spl:1908` leaves `text_map_without` private while sibling `i64_map_without` at `:1930` is `pub fn`, yet `returned_struct_free_v1.spl:34,:7208`, `module_lowering.spl:345,:5477`, and `mir_lowering_stmts.spl:43,:3992` import and call it). Left untouched in this evidence-only PR to avoid unnecessary `compiler_mir` pack churn during P3b; track as a tiny follow-up visibility fix.
- **Passing Existing `_spec.spl` Paths (`>= 2` distinct):**
  - `test/01_unit/compiler/50.mir/object_method_lend_release_spec.spl` — **21/21 PASS**
  - `test/01_unit/compiler/mir/native_helper_release_passes_native_spec.spl` — **3/3 PASS** (pins `aot.literal_object_locals == false` and `jit.literal_object_locals == true`)
  - `test/01_unit/compiler/50.mir/returned_struct_free_let_verdicts_spec.spl` — **13/13 PASS** (pins `f_object`/`f_object_lend`/`f_factory` object-lane vs AOT-lane verdicts)
- **Recommended Disposition:** **`STAYS BLOCKED`** (keep `blk_open`: M6 counted class runtime ownership / general RC).

---

### 3. `native_replaced_record_local_never_freed_2026-12-25`

- **Canonical Shard:** `doc/08_tracking/bug/db/native_replaced_record_local_never_freed_2026-12-25.sdn` (`P2`, `open`)
- **Reproducer Shapes:**
  1. `r = Dist(value: r.value + 1)` (`struct` constructor overwrite)
  2. `r = bump(r)` (`struct` call overwrite)
  3. `sum = sum + one` (`struct` with `__add__` overwrite)
  4. `sum = sum + one` (`unit UDist: i64` operator overwrite)
  5. `r = bump_u(r)` (`unit UDist: i64` call overwrite)
- **Source & Empirical Audit:**
  1. **Shard unmeasured gap closed:** Investigation log 0 noted *"The struct loops were not repeated with the passes on."* Our live AOT LLVM probe matrix with `driver_mir_release_passes` ON proves that Site-J parameter entry-copy frees (`struct_param_copy_free_on_exit_spec.spl`) **already reclaim the extra argument copies** (`bug3_struct_make`: `rt_free=1` in `bump`, `+14,484 KB` = 1x; `bug3_struct_add`: `rt_free=2` in `__add__`, `+14,492 KB` = 1x). All 5 shapes now leak **exactly 1 record per iteration** (~74 B/iter): the overwritten old local holding the previous record/unit.
  2. **Why `returned_struct_free_v1.spl` does not free overwritten record/unit locals (and why adding a default-mode shape list is unsafe and ruled out):**
     - **Fable ruling 2026-12-24:** The shard's own description line 3 explicitly places this bug in the same family as `native_local_class_instance_never_freed_2026-12-24` (*"whose blocker holds the ruling that this family is released by general reference counting and not by another list of shapes"*).
     - **Pinned AOT characterization:** `scan_literal_struct_let_v1` (`returned_struct_free_v1.spl:2722`) and `compute_struct_return_releases_v1` (`:5649`) pass `allow_overwrite = false` to `rsf_ix_escape_scan_v1`, explicitly rejecting reassigned locals (`test/01_unit/compiler/50.mir/returned_struct_free_let_verdicts_spec.spl:385` pins `expect(let_verdicts("f_reassigned")).to_equal("")`).
     - **`unit` types alias across calls/returns:** `returned_struct_free_v1.spl:1625,:1670` exclude `custom_primitive_bound_or_key_v1` (`unit` / `newtype`). Simultaneously, `function_lowering.spl:1327` keeps unit parameters copy-free and `function_lowering.spl:1743` / `expr_dispatch.spl:9239` skip unit return copies (`not custom_primitive_bound_or_key_v1`). Thus `fn relay(u: UDist) -> UDist: u` returns the caller's exact pointer; freeing an overwritten `unit` local without ownership/copy proofs or RC would **double-free / use-after-free** on `r = relay(r)`.
     - **Non-trivial struct aliasing & checkpoint safety:** Structs with nested/container/optional fields still have active container/store aliasing (`native_record_element_binding_shares_2026-12-23`, blocked on Decision 29 + M6) and call-argument temporaries (`native_record_built_as_argument_never_freed_2026-12-26`). Every pass in `returned_struct_free_v1.spl` must also stay isolated from `rsf_has_transient_scope_control_v1` (`:1946,:3013,:5579,:5581,:6346,:6366`) and per-function checkpoints (PR #21463, `mir_fn_scope_checkpoint_spec.spl`).
     - **Scope mismatch of a narrow hack:** Even a speculative `allow_overwrite` hack for `r = StructCtor(r.value + 1)` alone would leave 4 of the 5 reproducer shapes (`struct` `bump(r)`/`__add__` where `r` is passed to a call, and all `unit` shapes) unfixed while violating the Fable ruling and breaking the pinned `f_reassigned == ""` characterization test.
- **Passing Existing `_spec.spl` Paths (`>= 2` distinct):**
  - `test/01_unit/compiler/50.mir/returned_struct_free_spec.spl` — **14/14 PASS**
  - `test/01_unit/compiler/50.mir/returned_struct_free_let_verdicts_spec.spl` — **13/13 PASS** (pins `f_reassigned == ""`)
  - `test/01_unit/compiler/50.mir/struct_literal_local_release_spec.spl` — **16/16 PASS**
  - `test/01_unit/compiler/50.mir/struct_param_copy_free_on_exit_spec.spl` — **15/15 PASS**
  - `test/01_unit/compiler/50.mir/returned_struct_free_body_index_spec.spl` — **8/8 PASS**
  - `test/01_unit/compiler/50.mir/by_value_array_param_push_overwrite_free_spec.spl` — **6/6 PASS** (array overwrite contrast baseline)
- **Recommended Disposition:** **`STAYS BLOCKED`** (add `blk_open` citing the 2026-12-24 Fable ruling / M6 real `Drop` & overwrite release + unit/record ownership; append live AOT release-passes-on measurements closing the shard's unmeasured struct-loop gap).

---

## Aggregate Verification Summary

- **Existing Simple Unit Specs (`10` distinct `_spec.spl` files via seed `--mode=interpreter --no-db`):** **106/106 PASS (0 failed, 0 skipped)**
  1. `test/01_unit/compiler/50.mir/returned_struct_free_spec.spl` — 14/14 PASS
  2. `test/01_unit/compiler/50.mir/returned_struct_free_let_verdicts_spec.spl` — 13/13 PASS
  3. `test/01_unit/compiler/50.mir/returned_struct_free_body_index_spec.spl` — 8/8 PASS
  4. `test/01_unit/compiler/50.mir/object_method_lend_release_spec.spl` — 21/21 PASS
  5. `test/01_unit/compiler/50.mir/struct_literal_local_release_spec.spl` — 16/16 PASS
  6. `test/01_unit/compiler/50.mir/struct_param_copy_free_on_exit_spec.spl` — 15/15 PASS
  7. `test/01_unit/compiler/50.mir/mir_fn_scope_checkpoint_spec.spl` — 5/5 PASS
  8. `test/01_unit/compiler/50.mir/by_value_array_param_push_overwrite_free_spec.spl` — 6/6 PASS
  9. `test/01_unit/compiler/mir/native_helper_release_passes_native_spec.spl` — 3/3 PASS
  10. `test/01_unit/compiler/50.mir/rc_stage3_fresh_and_borrowing_text_spec.spl` — 5/5 PASS
- **C Runtime Selfcheck (`clang -O1`):** `src/runtime/test/rt_dict_free_deep_selfcheck.c` — **PASS (10/10 cases, 0 failures)**
- **Live AOT LLVM Probes (`driver_mir_release_passes` ON, glibc `M_PERTURB`):** **9/9 built & executed cleanly** (baseline + control + Bug 1 + Bug 2 + all 5 Bug 3 shapes)

## Unblock Roadmap (M6 / General RC)

1. **Bug 1 (`native_local_dict_never_freed_2026-12-24`):** Under M6, extend `rt_rc_share_fresh_value` (`runtime_native.c:13318`) and `rc_retain_v1.spl` (or M6 `Drop` lowering) to own `RT_VALUE_HEAP_DICT` roots and release non-interned keys/values safely without attempting to free process-interned/short-cache string keys.
2. **Bug 2 (`native_local_class_instance_never_freed_2026-12-24`):** Under M6 (OD2), give AOT native class allocations identifiable runtime RC headers so `rt_rc_retain_value`/`rt_rc_release_value` and `rc_retain_v1.spl` count class locals, method receivers, and field stores uniformly without enabling the mutually-exclusive JIT `free_literal_object_locals` shape list.
3. **Bug 3 (`native_replaced_record_local_never_freed_2026-12-25`):** Under M6 (`unified_memory_model_plan.md` §2 Rule 6, §6, §7), implement real MIR `Drop` lowering for value records and `unit` bindings at scope exit and overwrite (paired with Decision 29 / `native_record_element_binding_shares_2026-12-23` value-copy semantics and `unit` return/param ownership so `r = relay(r)` cannot alias-free).
