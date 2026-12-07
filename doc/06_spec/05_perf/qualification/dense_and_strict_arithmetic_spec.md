# Dense Array MIR Optimization, Strict FP64 Repeat, and A16 Native Pool ABI

> Performance qualification specification for Lane 3 (`PERF-Q3A-MIR-A16`) on top of `release/1.0.0`. Exercises four compiler optimization and ABI invariants across the pure-Simple MIR optimizer, MIR lowering, and LLVM IR backend:

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Dense Array MIR Optimization, Strict FP64 Repeat, and A16 Native Pool ABI

Performance qualification specification for Lane 3 (`PERF-Q3A-MIR-A16`) on top of `release/1.0.0`. Exercises four compiler optimization and ABI invariants across the pure-Simple MIR optimizer, MIR lowering, and LLVM IR backend:

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PERF-Q3A-MIR-A16 |
| Category | Compiler / Performance Qualification |
| Status | Active |
| Requirements | N/A |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/05_perf/qualification/dense_and_strict_arithmetic_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Performance qualification specification for Lane 3 (`PERF-Q3A-MIR-A16`) on top of
`release/1.0.0`. Exercises four compiler optimization and ABI invariants across
the pure-Simple MIR optimizer, MIR lowering, and LLVM IR backend:

1. **Dense/Typed BCE & LICM Recognition**: `BoundsCheckElimination` and
   `LoopInvariantMotion` recognize `rt_typed_f64_at`, `rt_typed_f64_set`,
   `rt_bytes_u8_at`, `rt_bytes_u8_set`, `rt_typed_words_i64_at`,
   `rt_typed_words_i64_set`, `rt_typed_words_u32_at`, and
   `rt_typed_words_u64_at` as length- and structure-preserving while failing
   closed on foreign callbacks, length-mutating pushes, and unvalidated
   zero-trip loop bodies.
2. **LLVM Dense Read/Cold Attributes**: LLVM IR runtime declarations for
   `@rt_typed_f64_at`, `@rt_bytes_u8_at`, and `@rt_array_len` carry
   `nounwind willreturn memory(read)` and `@simple.dense.*` `slow:` fallback
   calls carry `cold`.
3. **Packed `[f64]` ArrayRepeat & Strict FP64 Order**: `[f64; count]`
   expressions lower onto `rt_array_new_with_cap_f64` + `rt_typed_f64_push` on
   hosted targets while keeping baremetal and non-f64 arrays on
   `rt_array_repeat`, and preserving strict IEEE-754 FP64 ordering
   (`has_fast_math == false`).
4. **A16 Native Pool i64 Return ABI Default**: Zero-arity capturing `-> i64`
   closures emit `rt_core_closure_new_native_i64_0_v1` +
   `rt_pool_native_i64_0_abi_v1` by default on hosted ELF LLVM targets (unless
   `SIMPLE_NATIVE_POOL_I64_RETURN_ABI=0`), while non-ELF, baremetal, and
   Cranelift targets stay on `rt_closure_new`.

## Purpose and Audience

For compiler maintainers owning `60.mir_opt`, `50.mir`, and `70.backend`.

## Examples

```simple
# Packed f64 repeat + dense BCE/LICM loop
fn dot_zero(n: i64) -> [f64]:
    val buf: [f64] = [0.0; n]
    buf

# Zero-arity capturing i64 closure for native pool A16 ABI
fn make_worker(k: i64) -> fn() -> i64:
    \: k + 1
```

## Scenarios

### PERF-Q3A dense MIR optimization, packed f64 repeat, strict FP64, and A16 ABI

#### eliminates bounds checks and hoists metadata across typed dense runtime calls

- Verify BCE and LICM recognize all typed f64, u8, i64, u32, and u64 dense runtime accessors
   - Expected: mir_is_structure_preserving_collection_runtime(sym) is true
   - Expected: mir_is_structure_preserving_collection_runtime("rt_typed_f64_push") is false
   - Expected: q3a_count_bounds_checks(func) equals `1`
   - Expected: q3a_count_bounds_checks(bce_opt) equals `0`
   - Expected: bce.removed_checks equals `1`
   - Expected: q3a_count_block_calls(licm_opt.blocks[0], "rt_array_len") equals `2`
   - Expected: q3a_count_block_calls(licm_opt.blocks[0], "rt_f64_array_data") equals `1`
   - Expected: q3a_count_block_calls(licm_opt.blocks[1], "rt_array_len") equals `0`
   - Expected: q3a_count_block_calls(licm_opt.blocks[2], "rt_array_len") equals `0`
   - Expected: q3a_count_block_calls(licm_opt.blocks[2], "rt_f64_array_data") equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify BCE and LICM recognize all typed f64, u8, i64, u32, and u64 dense runtime accessors")
val symbols = [
    "rt_typed_f64_at", "rt_typed_f64_set",
    "rt_bytes_u8_at", "rt_bytes_u8_set",
    "rt_typed_words_i64_at", "rt_typed_words_i64_set",
    "rt_typed_words_u32_at", "rt_typed_words_u64_at"
]
for sym in symbols:
    expect(mir_is_structure_preserving_collection_runtime(sym)).to_equal(true)
expect(mir_is_structure_preserving_collection_runtime("rt_typed_f64_push")).to_equal(false)

val func = q3a_build_typed_dense_loop("safe")
expect(q3a_count_bounds_checks(func)).to_equal(1)

var bce = create_bounds_check_elim_pass()
val bce_opt = bce.run_on_function(func)
expect(q3a_count_bounds_checks(bce_opt)).to_equal(0)
expect(bce.removed_checks).to_equal(1)

var licm = LoopInvariantMotion.new()
val licm_opt = licm.optimize_function(func)
expect(q3a_count_block_calls(licm_opt.blocks[0], "rt_array_len")).to_equal(2)
expect(q3a_count_block_calls(licm_opt.blocks[0], "rt_f64_array_data")).to_equal(1)
expect(q3a_count_block_calls(licm_opt.blocks[1], "rt_array_len")).to_equal(0)
expect(q3a_count_block_calls(licm_opt.blocks[2], "rt_array_len")).to_equal(0)
expect(q3a_count_block_calls(licm_opt.blocks[2], "rt_f64_array_data")).to_equal(0)
```

</details>

#### fails closed on foreign callbacks, length-mutating pushes, and unvalidated zero-trip bodies

- Retain bounds checks and inhibit unsafe hoisting under callback, push, or unvalidated body
   - Expected: q3a_count_bounds_checks(bce_cb_opt) equals `1`
   - Expected: bce_cb.removed_checks equals `0`
   - Expected: q3a_count_block_calls(licm_cb_opt.blocks[0], "rt_f64_array_data") equals `0`
   - Expected: q3a_count_bounds_checks(bce_push_opt) equals `1`
   - Expected: bce_push.removed_checks equals `0`
   - Expected: q3a_count_block_calls(licm_push_opt.blocks[0], "rt_f64_array_data") equals `0`
   - Expected: q3a_count_block_calls(licm_unval_opt.blocks[0], "rt_f64_array_data") equals `0`
   - Expected: q3a_count_block_calls(licm_unval_opt.blocks[2], "rt_f64_array_data") equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain bounds checks and inhibit unsafe hoisting under callback, push, or unvalidated body")
val cb_fn = q3a_build_typed_dense_loop("foreign-callback")
var bce_cb = create_bounds_check_elim_pass()
val bce_cb_opt = bce_cb.run_on_function(cb_fn)
expect(q3a_count_bounds_checks(bce_cb_opt)).to_equal(1)
expect(bce_cb.removed_checks).to_equal(0)

var licm_cb = LoopInvariantMotion.new()
val licm_cb_opt = licm_cb.optimize_function(cb_fn)
expect(q3a_count_block_calls(licm_cb_opt.blocks[0], "rt_f64_array_data")).to_equal(0)

val push_fn = q3a_build_typed_dense_loop("mutates-push")
var bce_push = create_bounds_check_elim_pass()
val bce_push_opt = bce_push.run_on_function(push_fn)
expect(q3a_count_bounds_checks(bce_push_opt)).to_equal(1)
expect(bce_push.removed_checks).to_equal(0)

var licm_push = LoopInvariantMotion.new()
val licm_push_opt = licm_push.optimize_function(push_fn)
expect(q3a_count_block_calls(licm_push_opt.blocks[0], "rt_f64_array_data")).to_equal(0)

val unvalidated_fn = q3a_build_typed_dense_loop("unvalidated-body")
var licm_unval = LoopInvariantMotion.new()
val licm_unval_opt = licm_unval.optimize_function(unvalidated_fn)
expect(q3a_count_block_calls(licm_unval_opt.blocks[0], "rt_f64_array_data")).to_equal(0)
expect(q3a_count_block_calls(licm_unval_opt.blocks[2], "rt_f64_array_data")).to_equal(1)
```

</details>

#### emits memory(read) on dense read declarations and cold on slow fallback calls

- Inspect MirToLlvm IR declarations and @simple.dense.* slow fallback calls
   - Expected: llvm_first_duplicate_ssa_def(ir) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect MirToLlvm IR declarations and @simple.dense.* slow fallback calls")
val ir = q3a_make_llvm_dense_ir()
expect(llvm_first_duplicate_ssa_def(ir)).to_equal("")
expect(ir).to_contain("declare i64 @rt_array_len(ptr) nounwind willreturn memory(read)")
expect(ir).to_contain("declare i64 @rt_bytes_u8_at(ptr, i64) nounwind willreturn memory(read)")
expect(ir).to_contain("declare double @rt_typed_f64_at(ptr, i64) nounwind willreturn memory(read)")
expect(ir).to_contain("call double @rt_typed_f64_at(ptr %arr, i64 %idx) cold")
expect(ir).to_contain("call i8 @rt_typed_f64_set(ptr %arr, i64 %idx, double %val) cold")
expect(ir).to_contain("call i64 @rt_bytes_u8_at(ptr %arr, i64 %idx) cold")
expect(ir).to_contain("call i64 @rt_typed_words_u64_at(ptr %arr, i64 %idx) cold")
expect(ir).to_contain("call i64 @rt_typed_words_u32_at(ptr %arr, i64 %idx) cold")
expect(ir).to_contain("call i64 @rt_array_len(ptr %arr) cold")
```

</details>

#### lowers f64 ArrayRepeat via packed f64 allocation and preserves strict FP64 order

- Verify [f64; n] lowers to rt_array_new_with_cap_f64 + rt_typed_f64_push on hosted targets
   - Expected: hosted.errors.join(" | ") equals ``
   - Expected: hosted.has_fast_math_fn is false
   - Expected: q3a_count_name(hosted.callees, "rt_array_new_with_cap_f64") equals `2`
   - Expected: q3a_count_name(hosted.callees, "rt_typed_f64_push") equals `2`
   - Expected: q3a_count_name(hosted.callees, "rt_array_repeat") equals `0`
   - Expected: q3a_count_name(hosted.callees, "rt_value_float") equals `0`
   - Expected: q3a_count_name(hosted.block_labels, "array_repeat_f64_cond") equals `2`
- Verify baremetal and non-f64 ArrayRepeat keep rt_array_repeat
   - Expected: bare.errors.join(" | ") equals ``
   - Expected: q3a_count_name(bare.callees, "rt_array_new_with_cap_f64") equals `0`
   - Expected: q3a_count_name(bare.callees, "rt_array_repeat") equals `2`
   - Expected: i64_audit.errors.join(" | ") equals ``
   - Expected: q3a_count_name(i64_audit.callees, "rt_array_repeat") equals `1`
   - Expected: q3a_count_name(i64_audit.callees, "rt_array_new_with_cap_f64") equals `0`
- Verify strict IEEE-754 FP64 non-associativity is preserved
   - Expected: tiny_lhs == 0.5 is true
   - Expected: tiny_rhs == 0.0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify [f64; n] lowers to rt_array_new_with_cap_f64 + rt_typed_f64_push on hosted targets")
val f64_repeat_src =
    "fn probe(n: i64, x: f64) -> f64:\n" +
    "    val xs: [f64] = [0.0; n]\n" +
    "    val ys = [x; 4]\n" +
    "    ys[0] + xs[0]\n"
val hosted = q3a_lower_source(f64_repeat_src, "x86_64-unknown-linux-gnu", "llvm", "probe")
expect(hosted.errors.join(" | ")).to_equal("")
expect(hosted.has_fast_math_fn).to_equal(false)
expect(q3a_count_name(hosted.callees, "rt_array_new_with_cap_f64")).to_equal(2)
expect(q3a_count_name(hosted.callees, "rt_typed_f64_push")).to_equal(2)
expect(q3a_count_name(hosted.callees, "rt_array_repeat")).to_equal(0)
expect(q3a_count_name(hosted.callees, "rt_value_float")).to_equal(0)
expect(q3a_count_name(hosted.block_labels, "array_repeat_f64_cond")).to_equal(2)

step("Verify baremetal and non-f64 ArrayRepeat keep rt_array_repeat")
val bare = q3a_lower_source(f64_repeat_src, "x86_64-unknown-none", "llvm", "probe")
expect(bare.errors.join(" | ")).to_equal("")
expect(q3a_count_name(bare.callees, "rt_array_new_with_cap_f64")).to_equal(0)
expect(q3a_count_name(bare.callees, "rt_array_repeat")).to_equal(2)

val i64_repeat_src =
    "fn probe(n: i64) -> i64:\n" +
    "    val xs = [0; n]\n" +
    "    xs[0]\n"
val i64_audit = q3a_lower_source(i64_repeat_src, "x86_64-unknown-linux-gnu", "llvm", "probe")
expect(i64_audit.errors.join(" | ")).to_equal("")
expect(q3a_count_name(i64_audit.callees, "rt_array_repeat")).to_equal(1)
expect(q3a_count_name(i64_audit.callees, "rt_array_new_with_cap_f64")).to_equal(0)

step("Verify strict IEEE-754 FP64 non-associativity is preserved")
val big: f64 = 10000000000000000.0
val neg_big: f64 = -big
val tiny: f64 = 0.5
val tiny_lhs: f64 = (big + neg_big) + tiny
val tiny_rhs: f64 = big + (neg_big + tiny)
expect(tiny_lhs == 0.5).to_equal(true)
expect(tiny_rhs == 0.0).to_equal(true)
```

</details>

#### defaults A16 native pool i64 return ABI on hosted ELF LLVM builds and guards non-ELF/Cranelift

- Verify zero-arity capturing -> i64 closure lowering across target policies
   - Expected: linux_llvm.errors.join(" | ") equals ``
   - Expected: q3a_count_name(linux_llvm.callees, "rt_closure_new") equals `1`
   - Expected: q3a_count_name(linux_llvm.callees, "rt_core_closure_new_native_i64_0_v1") equals `0`
   - Expected: q3a_count_name(linux_llvm.callees, "rt_pool_native_i64_0_abi_v1") equals `0`
   - Expected: q3a_count_name(linux_llvm.callees, "rt_core_closure_new_native_i64_0_v1") equals `1`
   - Expected: q3a_count_name(linux_llvm.callees, "rt_pool_native_i64_0_abi_v1") equals `1`
   - Expected: q3a_count_name(linux_llvm.callees, "rt_closure_new") equals `0`
   - Expected: freebsd_llvm.errors.join(" | ") equals ``
   - Expected: q3a_count_name(freebsd_llvm.callees, "rt_closure_new") equals `1`
   - Expected: q3a_count_name(freebsd_llvm.callees, "rt_core_closure_new_native_i64_0_v1") equals `1`
   - Expected: safe.errors.join(" | ") equals ``
   - Expected: q3a_count_name(safe.callees, "rt_closure_new") equals `1`
   - Expected: q3a_count_name(safe.callees, "rt_core_closure_new_native_i64_0_v1") equals `0`
   - Expected: cl_audit.errors.join(" | ") equals ``
   - Expected: q3a_count_name(cl_audit.callees, "rt_closure_new") equals `1`
   - Expected: q3a_count_name(cl_audit.callees, "rt_core_closure_new_native_i64_0_v1") equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify zero-arity capturing -> i64 closure lowering across target policies")
val closure_src =
    "fn make_worker(k: i64) -> fn() -> i64:\n" +
    "    val worker: fn() -> i64 = \\: k + 1\n" +
    "    worker\n"
val env_policy = env_get_opt("SIMPLE_NATIVE_POOL_I64_RETURN_ABI") ?? ""
val linux_llvm = q3a_lower_source(closure_src, "x86_64-unknown-linux-gnu", "llvm", "make_worker")
expect(linux_llvm.errors.join(" | ")).to_equal("")
if env_policy == "0":
    expect(q3a_count_name(linux_llvm.callees, "rt_closure_new")).to_equal(1)
    expect(q3a_count_name(linux_llvm.callees, "rt_core_closure_new_native_i64_0_v1")).to_equal(0)
    expect(q3a_count_name(linux_llvm.callees, "rt_pool_native_i64_0_abi_v1")).to_equal(0)
else:
    expect(q3a_count_name(linux_llvm.callees, "rt_core_closure_new_native_i64_0_v1")).to_equal(1)
    expect(q3a_count_name(linux_llvm.callees, "rt_pool_native_i64_0_abi_v1")).to_equal(1)
    expect(q3a_count_name(linux_llvm.callees, "rt_closure_new")).to_equal(0)

val freebsd_llvm = q3a_lower_source(closure_src, "x86_64-unknown-freebsd", "llvm", "make_worker")
expect(freebsd_llvm.errors.join(" | ")).to_equal("")
if env_policy == "0":
    expect(q3a_count_name(freebsd_llvm.callees, "rt_closure_new")).to_equal(1)
else:
    expect(q3a_count_name(freebsd_llvm.callees, "rt_core_closure_new_native_i64_0_v1")).to_equal(1)

if env_policy != "1":
    for non_elf_target in ["x86_64-apple-darwin", "x86_64-pc-windows-gnu", "x86_64-unknown-none"]:
        val safe = q3a_lower_source(closure_src, non_elf_target, "llvm", "make_worker")
        expect(safe.errors.join(" | ")).to_equal("")
        expect(q3a_count_name(safe.callees, "rt_closure_new")).to_equal(1)
        expect(q3a_count_name(safe.callees, "rt_core_closure_new_native_i64_0_v1")).to_equal(0)

    val cl_audit = q3a_lower_source(closure_src, "x86_64-unknown-linux-gnu", "cranelift", "make_worker")
    expect(cl_audit.errors.join(" | ")).to_equal("")
    expect(q3a_count_name(cl_audit.callees, "rt_closure_new")).to_equal(1)
    expect(q3a_count_name(cl_audit.callees, "rt_core_closure_new_native_i64_0_v1")).to_equal(0)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
