# Lane W3-DICT-F64-ABSENT-P2 Evidence Receipt (2026-12-27)

- **Lane:** `W3-DICT-F64-ABSENT-P2`
- **Branch:** `work/rel100-w3-dict-f64-absent-p2-20261227` (base `origin/release/1.0.0` @ `ff9249b55a`)
- **Host / Environment:** `linux_x86_64`
- **Tooling:**
  - Seed interpreter / spec harness: `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test --mode=interpreter --no-db` and `run --mode=interpreter` / `run --mode=jit`
  - Pure-Simple HIR interpreter (`simple-debug`): `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0 /home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug run ...`
  - Native LLVM lowering + C runtime execution: `test.helpers.native_program_run.{native_program_output, native_program_build}`
  - C runtime selfcheck (`clang` 23.1.9 via `scripts/setup/llvm-toolchain-env.shs`): `src/runtime/test/rt_dict_float_key_exactness_selfcheck.c`
- **Source / Shard Edits Made:** None to `src/**`, `doc/08_tracking/bug/bug_db.sdn`, or `doc/08_tracking/bug/db/*.sdn` (single-writer rule + avoiding speculative ABI/policy breaks on undecided/blocked multi-step rules).

---

## Summary Table

| Bug ID | Audit Result on `ff9249b55a` | Progress Since Filing | Remaining Blocker | Recommended Disposition |
|---|---|---|---|---|
| `dict_absent_key_differs_per_lane_2026-12-24` | **Step 3 (HIR interpreter) is DONE** (`ad0b322c1c`, 2026-12-26). **Step 1** (`W-DICT-OPTIONAL-KEY` warning only, no Phase 3 build census yet), **Step 2a** (native static `K?`: only struct/tuple panic with old message; text/int/enum/class still do not stop), **Step 2b** (native generic `T` / `any` / erased `dict`: open; required before closure), and **Step 4** (seed interpreter + JIT: open) remain unclosed. | Step 3 (HIR interpreter) landed in `ad0b322c1c` across `interpreter_binop.spl`, `interpreter_control.spl`, `interpreter_expr.spl`, `interpreter_places.spl`. | `blk_steps` narrowed: Step 1 Phase 3 census & warning->error promotion (cannot run full compiler build during active P3b bootstrap); Step 2a native static `K?` stop & message unification after Step 1 tree cleanup; Step 2b native generic `T` & `any` tagged-vs-raw provenance; Step 4 bootstrap seed interpreter/JIT stop. | **`STAYS BLOCKED`** (Step 3 complete; narrow `blk_steps` to Steps 1, 2a, 2b, 4) |
| `dict_f64_key_differs_between_lanes_2026-12-25` | **All 5 lanes + `f32` + `unit` over `f64` empirically measured** (closing the shard's 3 unmeasured gaps: `f32`, core interpreter, Cranelift JIT). All 5 lanes diverge sharply (including a newly identified Cranelift JIT raw-bit bypass of `dict.rs`'s boxed-float IEEE `==`). Shard explicitly leaves the language rule undecided (*"either refused with a message or compared as `==` does"*; *"Decision 48 step 2 keeps that refusal until this row is decided"*), with irreconcilable conflicts across existing stdlib callers (`statistics.spl:123`) and pinned contract tests (`rt_dict_float_key_exactness_selfcheck.c` P4 NAN, `native_tuple_key_nan_member_unreachable_2026-12-24`, `interpreter_struct_dict_key_float_not_compared_as_eq_2026-12-24`). | Complete 5-lane empirical matrix measured for `f64`, `f32`, `0.0`/`-0.0`, `NaN`, and `unit Km: f64`. | Explicit language-owner policy decision required between Option A (refuse float dict keys everywhere), Option B1 (IEEE `==`: `-0.0 == 0.0`, `NaN != NaN`), and Option B2 (canonicalized bits: `-0.0 == 0.0`, `NaN` findable). | **`STAYS BLOCKED`** (awaiting explicit language-owner decision on float dict key rule) |

---

## 1. `dict_absent_key_differs_per_lane_2026-12-24`

- **Canonical Shard:** `doc/08_tracking/bug/db/dict_absent_key_differs_per_lane_2026-12-24.sdn` (`P2`, `open`)
- **Linked Bug Doc:** `doc/08_tracking/bug/dict_absent_key_differs_per_lane_2026-12-24.md` (Decision 32)
- **Recommended Disposition:** **`STAYS BLOCKED`** (Step 3 HIR interpreter is complete; Steps 1, 2a, 2b, and 4 remain open and ordered behind Phase 3 tree census)

### Step-by-Step Source & Live Probe Audit (`ff9249b55a`)

1. **Step 1 — Type Inference (`W-DICT-OPTIONAL-KEY` warning -> Phase 3 census -> compile error): STILL WARNING**
   - `src/compiler/30.types/type_infer/inference_expr.spl:820-859`: `report_optional_dict_key`, `report_optional_key`, and `report_optional_key_declaration` emit `[W-DICT-OPTIONAL-KEY]` as a warning (only `(index)` is kept as an error under explicit `simple check` / `Deny` profile in `src/compiler/80.driver/hir_typecheck_consumer_v1.spl:337-341` and `src/compiler/90.tools/lint/semantic_check.spl:134`).
   - Live probe via `simple-debug run` confirmed the warning prints cleanly on default runs:
     `[typecheck] .tmp.w3_probe_absent: 14:8: [W-DICT-OPTIONAL-KEY] (index) a dictionary key of type 'text?' in function 'main': ...`
     `[typecheck-count] W-DICT-OPTIONAL-KEY count=1 module=.tmp.w3_probe_absent`
   - Blocker `blk_steps` requires counting `W-DICT-OPTIONAL-KEY` across a full cold-cache Phase 3 self-hosted build and repairing live call sites in `src/` before promoting to an error (and before enabling runtime stops that would crash uncounted sites during Stage-3/Stage-4 bootstrap).

2. **Step 2a — Native Stop for Static `K?`: INCOMPLETE (struct/tuple only, old message)**
   - `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:3224-3282` (`dict_key_some_payload_v1`) and `src/compiler/50.mir/_MirLoweringExpr/tuple_dict_key_v1.spl:78`: only single-word struct (`S?`) and tuple (`(T...)?`) keys check `rt_is_some` and panic — still with the pre-Decision-32 message `"dict key of type '{name}?' is None; an Optional struct key must be Some"` (pinned by `optional_struct_dict_key_none_native_spec.spl:25` and `tuple_dict_key_native_spec.spl:54`).
   - `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:1491-1535` (`option_dict_key_payload_v1`):
     - `Str` (`text?`): calls `option_payload_or_self(local)` with no `rt_is_some` guard -> `None` passes `RT_NIL == 3` straight into `rt_dict_set`/`rt_dict_contains` as an ordinary key.
     - `Int`/`Float`/`Bool`/`Char` (`i64?`, etc.): deliberately calls `scalar_option_word_v1(local, true)` (`allow_absent = true`, added in `623e8cefbf`, explicitly pinned by `option_number_places_native_spec.spl:37` + `test/fixtures/compiler/option_number_places/programs.spl:9` *"an absent key is refused later, decision 32"*).
     - `Enum` (`Tint?`) and `Class` (`Cls?`): fall through with no `rt_is_some` guard.
     - `lower_dict_lit` (`method_calls_literals.spl:10225`) and `Dict.set` (`method_calls_literals.spl:6505`) do not route through `option_dict_key_payload_v1`.
   - **Live native LLVM probe (`native_program_output`):**
     - `dt: Dict<text, i64> = {"a": 1}; val kt: text? = None; dt[kt] = 2` -> `text_len=2 text_has=true` (absent key stored as an ordinary key!)
     - `di: Dict<i64, i64> = {3: 1}; val ki: i64? = None` -> `int_get=-1 int_has=false`
     - `de: Dict<Tint, i64> = {Tint.Red: 1}; val ke: Tint? = None` -> `enum_has=false`
     - `dc: Dict<Cls, i64> = {}; val kc: Cls? = None` -> `class_has=false`
   - Enabling Step 2a panics before Step 1's full-tree census & cleanup would break 3 pinned native specs (`optional_struct_dict_key_none_native_spec.spl`, `tuple_dict_key_native_spec.spl`, `option_number_places_native_spec.spl`) and risk crashing uncounted `W-DICT-OPTIONAL-KEY` sites in `src/compiler/**` during bootstrap.

3. **Step 2b — Native Stop for Unknown Static Type (generic `T`, `any`, erased `dict`): OPEN (HARD CLOSURE GATE)**
   - Explicitly required before closure in both the canonical shard (`"Not finished before 2b"`) and `dict_absent_key_differs_per_lane_2026-12-24.md` (`"Until 2b is done such a key is still taken for an ordinary key by native code. The row must not be closed before."`).
   - Generic `fn f<K>(d: Dict<K, V>, k: K)` lowers to one erased body where `k` is a bare word (`RT_NIL == 3` collides with integer `3`), requiring generic call-site optional-key refusal (including cross-module calls and generic class instantiations) or specialized bodies.
   - `any` and erased `dict` locals can hold either tagged words or raw words; MIR lowering does not yet record tagged-vs-raw provenance per `any` local.

4. **Step 3 — HIR Interpreter: COMPLETE (`ad0b322c1c`, 2026-12-26)**
   - Implemented across all HIR interpreter dictionary operations:
     - `src/compiler/70.backend/backend/interpreter_binop.spl:775` (`in` / `not in`)
     - `src/compiler/70.backend/backend/interpreter_control.spl:2487,2505,2525,2532` (`set`/`insert`, `remove`, `get`, `contains_key`/`has`/`contains`)
     - `src/compiler/70.backend/backend/interpreter_expr.spl:304` (dict literal `{k: v}`)
     - `src/compiler/70.backend/backend/interpreter_places.spl:109,761,1285` (pinned key, `d[k]`, `d[k] = v`, `d[k] += v`)
   - Live probe via `simple-debug run` confirms: `Runtime error ... dictionary key is absent`.
   - *(Observation on separate Core interpreter `src/compiler/10.frontend/core/interpreter/`: still stringifies `nil` via `val_to_text(key)` on `__dict` structs, returning `[len=2, contains=true]`.)*

5. **Step 4 — Rust Bootstrap Seed (Interpreter & JIT): OPEN**
   - **Live probe (`simple run --mode=interpreter`):** `dt[kt] = 2` -> `text: len=2 has=true` (`src/compiler_rust/compiler/src/value_impl.rs:212,257` turns `Value::Nil` into `"nil"` and `Option::None` into `"Option::None"`).
   - **Live probe (`simple run --mode=jit`):** `dt[kt] = 2` -> `text: len=1 has=false` (`src/compiler_rust/runtime/src/value/dict.rs:328` silently returns `false` on `key.is_nil()`, while `rt_dict_get`/`rt_dict_contains`/`rt_dict_remove` return `NIL`/`false`).
   - Seed is bootstrap-only; must coordinate with Step 1 tree cleanup before changing seed dict key behavior.

### Passing Existing `_spec.spl` Paths (`6` distinct, `86/86 PASS`)

1. `test/01_unit/compiler/type_infer/dict_optional_key_spec.spl` — **15/15 PASS**
2. `test/01_unit/compiler/backend/interp_absent_option_untyped_place_repro_spec.spl` — **3/3 PASS**
3. `test/01_unit/compiler/backend/interp_absent_option_untyped_place_prevention_spec.spl` — **2/2 PASS**
4. `test/01_unit/compiler/backend/interpreter_option_number_places_spec.spl` — **61/61 PASS**
5. `test/01_unit/compiler/mir/optional_struct_dict_key_none_native_spec.spl` — **2/2 PASS**
6. `test/01_unit/compiler/mir/tuple_dict_key_native_spec.spl` — **3/3 PASS**

---

## 2. `dict_f64_key_differs_between_lanes_2026-12-25`

- **Canonical Shard:** `doc/08_tracking/bug/db/dict_f64_key_differs_between_lanes_2026-12-25.sdn` (`P2`, `open`)
- **Recommended Disposition:** **`STAYS BLOCKED`** (awaiting explicit language-owner decision between refusing float keys, IEEE `==` comparison, or canonicalized-bit comparison)

### Complete 5-Lane Empirical Matrix (`ff9249b55a`)

All three previously unmeasured dimensions noted in the shard (**`f32` keys**, **Core interpreter**, and **Cranelift JIT**) were measured live alongside Native LLVM, HIR interpreter, and Seed interpreter:

| Lane | `Dict<f64, i64>` (`1.5`, `2.5`) | `0.0` vs `-0.0` | `NaN` key (`has(nan)`) | `Dict<f32, i64>` | `unit Km: f64` as key |
|---|---|---|---|---|---|
| **Native LLVM + C runtime** (`src/runtime/runtime_native.c:17696,17861`) | `has1.5=true`, `has2.5=false` | **One key** (`d0=21 dneg0=21`, `len=3`; `-0.0` folded to `+0.0` in `rt_core_dict_float_bits`) | **`true`** (bitwise `rt_core_dict_key_eq`, pinned by `rt_dict_float_key_exactness_selfcheck.c` `P4 NAN`) | Identical (`has1.5=true`, `has2.5=false`, `d0=21`, `dneg0=21`, `len=3`, `has_nan=true`) | **Compile error** `E-MIR-STRUCT-DICT-KEY` (`expr_dispatch.spl:3264`) |
| **HIR Interpreter** (`src/compiler/00.common/runtime_value_v1.spl:386`) | **Error**: `dict key must be text, int, struct, or tuple` | N/A (refused) | N/A (refused) | **Error**: `dict key must be text, int, struct, or tuple` | **Accepted** for finite (`has1.5=true`, `0.0`/`-0.0` folded `d0=21 len=2`); **Error** on `NaN` (`_encode_dict_field_value_v1:350`) |
| **Core Interpreter** (`src/compiler/10.frontend/core/interpreter/_EvalOps/access_literal_assign_eval.spl:534,704`) | `contains(1.5)=true`, `contains(2.5)=false` | **One key** (`d0=21 dneg0=21`, `len=3`; `val_to_text` stringified key) | **`true`** (`contains(nan)=true`) | Identical (`[true, false, true, 21, 21, 3]`) | Stringified via `val_to_text` on `__dict` struct |
| **Seed Interpreter** (`src/compiler_rust/compiler/src/value_impl.rs:200`) | `has1.5=true`, `has2.5=false` | **TWO keys** (`d0=20 dneg0=21`, `len=4`; Rust `(-0.0).to_string() == "-0"`) | **`true`** (`"NaN"`) | Identical (`has1.5=true`, `has2.5=false`, `len=4`, `has_nan=true`) | Semantic error (`cannot cast f64 to Km`) |
| **Seed JIT (Cranelift)** (`--mode=jit`; `closures_structs.rs:4070`, `dict.rs:256,327`) | `has1.5=true`, `has2.5=false` | **TWO keys** (`d0=20 dneg0=21`, `len=4`) — see Cranelift root cause below | **`true`** — see Cranelift root cause below | Identical (`has1.5=true`, `has2.5=false`, `len=4`, `has_nan=true`) | `has1.5=true len=1` |

### Newly Identified Cranelift JIT Root Cause

- `src/compiler_rust/runtime/src/value/dict.rs:256,299,327,458` + `src/compiler_rust/runtime/src/value/sffi/equality.rs:144,306` implement boxed-float IEEE `==` semantics (`let non_float_key = !key.is_float();`, folding `-0.0 -> +0.0` in `value_hash_inner` and returning `false` for `NaN == NaN` in `value_eq_inner`).
- However, Cranelift codegen (`src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs:4070-4093`, mirrored in `src/compiler_rust/compiler/src/codegen/llvm/functions.rs:411`) deliberately leaves float dict keys **unboxed as raw 64-bit IEEE-754 bit patterns** (`box_dict_key` only boxes int/bool).
- Because the raw bit pattern is not `TAG_FLOAT` or a registered `HeapObjectType::Float`, `RuntimeValue::is_float()` (`core.rs:381`) returns `false`, so `dict.rs` takes the fast raw-word equality path `k.to_raw() == key.to_raw()`: `-0.0` (`0x8000_0000_0000_0000`) and `+0.0` (`0x0000_0000_0000_0000`) become **two distinct keys** while `NaN` (`0x7ff8_0000_0000_0000`) matches itself!

### Why No Speculative Code Edit Was Landed (Irreconcilable Policy Conflict)

The canonical shard explicitly leaves the language rule undecided (*"Wanted: one rule for float keys in every lane, either refused with a message or compared as `==` does. ... Decision 48 step 2 keeps that refusal until this row is decided."*). Each candidate rule conflicts with existing in-tree code or pinned contract tests:

1. **Option A — Refuse float dict keys (`f64`, `f32`, `unit` over float) in every lane:**
   - Breaks existing stdlib API `src/lib/common/math/statistics.spl:123` (`pub fn mode_single(values: [f64]) -> f64` uses `var counts: Dict<f64, i64> = {}`).
   - Breaks pinned tests: `test/01_unit/compiler/interpreter/dict_typed_scalar_keys_spec.spl:38`, `src/compiler_rust/compiler/src/codegen/local_execution_tests.rs:32` (`test_cranelift_jit_typed_dict_float_literal_key_compatibility`), and `src/runtime/test/rt_dict_float_key_exactness_selfcheck.c` (P0–P4).
2. **Option B1 — Allow float dict keys with IEEE `==` comparison (`-0.0 == 0.0`, `NaN != NaN`):**
   - Contradicts `src/runtime/runtime_native.c:17856-17865` (`rt_core_dict_key_eq` intentionally compares folded bits so NaN keys are findable), `src/runtime/test/rt_dict_float_key_exactness_selfcheck.c:115-126` (`P4 NAN` asserts `d[nan] == 42` and `len == 1`), `doc/08_tracking/bug/db/native_tuple_key_nan_member_unreachable_2026-12-24.sdn` (asks for bitwise NaN matching in tuple dict keys too), and `test/fixtures/compiler/tuple_equality/tuple_key_nan.spl`.
3. **Option B2 — Allow float dict keys with canonicalized-bit comparison (`-0.0 == 0.0`, `NaN` findable by bits):**
   - Contradicts the shard's own wording (*"either refused with a message or compared as `==` does"*), `doc/08_tracking/bug/db/interpreter_struct_dict_key_float_not_compared_as_eq_2026-12-24.sdn` (*"Coordinator decision: `==` is the rule for struct keys"*), and `src/compiler_rust/runtime/src/value/sffi/equality.rs:306`.

### Passing Existing `_spec.spl` Paths (`4` distinct, `37/37 PASS`) + C Selfcheck (`6/6 PASS`)

1. `test/01_unit/compiler/interpreter/dict_typed_scalar_keys_spec.spl` — **16/16 PASS**
2. `test/01_unit/compiler/backend/interpreter_dict_typed_keys_spec.spl` — **7/7 PASS**
3. `test/01_unit/compiler/backend/interpreter_tuple_dict_key_spec.spl` — **8/8 PASS**
4. `test/01_unit/compiler/backend/interpreter_sha256_and_struct_dict_key_spec.spl` — **6/6 PASS**
- C runtime selfcheck `src/runtime/test/rt_dict_float_key_exactness_selfcheck.c` (`clang` 23.1.9): **6/6 PASS (`failures=0`)** (`CAPABILITY OK`, `P0 CTRL`, `P1 RED`, `P2 KEYRT`, `P3 ZERO`, `P4 NAN`, `P5 PLAIN`).

---

## Aggregate Test Pass Summary

- **Simple specs (`10` distinct existing `_spec.spl` files, `--mode=interpreter --no-db`):** **123/123 PASS (0 failed, 0 skipped)**
  1. `test/01_unit/compiler/type_infer/dict_optional_key_spec.spl` — 15/15 PASS
  2. `test/01_unit/compiler/backend/interp_absent_option_untyped_place_repro_spec.spl` — 3/3 PASS
  3. `test/01_unit/compiler/backend/interp_absent_option_untyped_place_prevention_spec.spl` — 2/2 PASS
  4. `test/01_unit/compiler/backend/interpreter_option_number_places_spec.spl` — 61/61 PASS
  5. `test/01_unit/compiler/mir/optional_struct_dict_key_none_native_spec.spl` — 2/2 PASS
  6. `test/01_unit/compiler/mir/tuple_dict_key_native_spec.spl` — 3/3 PASS
  7. `test/01_unit/compiler/interpreter/dict_typed_scalar_keys_spec.spl` — 16/16 PASS
  8. `test/01_unit/compiler/backend/interpreter_dict_typed_keys_spec.spl` — 7/7 PASS
  9. `test/01_unit/compiler/backend/interpreter_tuple_dict_key_spec.spl` — 8/8 PASS
  10. `test/01_unit/compiler/backend/interpreter_sha256_and_struct_dict_key_spec.spl` — 6/6 PASS
- **C runtime selfcheck (`1` binary, `clang` 23.1.9):** **6/6 PASS (`failures=0`)**

## Next Steps to Unblock Both Rows

1. **For `dict_absent_key_differs_per_lane_2026-12-24`:**
   - Once P3b bootstrap finishes, run the cold-cache Phase 3 `W-DICT-OPTIONAL-KEY` census across `src/`, repair live non-frozen sites, and promote `W-DICT-OPTIONAL-KEY` to a compile error (Step 1).
   - Land Step 2a (native `rt_is_some` + `"dictionary key is absent"` across `text?`, `i64?`/`f64?`/`bool?`/`char?`, `enum?`, `struct?`, `class?`, `tuple?`, including dict literals and `.set`) and update `optional_struct_dict_key_none_native_spec.spl`, `tuple_dict_key_native_spec.spl`, and `option_number_places_native_spec.spl`.
   - Land Step 2b (generic `T` call-site optional-key refusal/specialization + `any` tagged-vs-raw tracking) and Step 4 (seed interpreter + JIT `"dictionary key is absent"` stop).
2. **For `dict_f64_key_differs_between_lanes_2026-12-25`:**
   - Language owner chooses one canonical rule across **Option A** (refuse float dict keys everywhere + rewrite `statistics.spl:123` `mode_single`), **Option B1** (IEEE `==`: `-0.0 == 0.0`, `NaN != NaN` + update `runtime_native.c`, `rt_dict_float_key_exactness_selfcheck.c`, `native_tuple_key_nan_member_unreachable_2026-12-24`), or **Option B2** (canonicalized bits: `-0.0 == 0.0`, `NaN` findable + reconcile with `interpreter_struct_dict_key_float_not_compared_as_eq_2026-12-24`), then align all 5 lanes (Native LLVM/C runtime, HIR interpreter `backend_dict_key_encode_v1`, Core interpreter, Seed interpreter `value_impl.rs`, and Seed JIT Cranelift `closures_structs.rs` / `dict.rs`) together with Decision 48 `unit` over `f64`.
