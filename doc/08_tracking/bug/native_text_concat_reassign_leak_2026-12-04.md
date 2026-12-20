# Native `out = out + piece` never freed the replaced text: class fix in MIR lowering

**Status:** FIXED IN SOURCE, MIR-LEVEL VERIFIED. Native RSS is not yet measured: that needs a compiler rebuilt from this tree, and the coordinator schedules that rebuild. See "Unproven until the next bootstrap".
**Filed:** 2026-12-04
**Tracking:** TODO 510. This record follows `native_text_concat_reassign_leak_2026-12-01.md`, which has the original measurement (6.45 GiB for 8,000 rows) and the opt-in `StringBuilderOpt` mitigation.
**Area:** pure-Simple MIR lowering, `src/compiler/50.mir/array_move/text_accum_release_v1.spl`, called from `src/compiler/50.mir/_MirLowering/function_lowering.spl` right after `end_function()`.

## Root cause (file:line, release/1.0.0 @ 209a01688b9)

Text `+` lowers to `rt_strcat_tagged` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, the `bin_is_str_concat` arm). That call is always a fresh allocation: `rt_core_concat_bytes_v1`, `src/runtime/runtime_native.c:5735`, mallocs and registers a new `RtCoreString`.

`out = ...` then becomes a plain `Copy` into the local. `lower_assign_var`, `src/compiler/50.mir/mir_lowering_stmts.spl:2632`, calls `emit_copy(local, result)`, and nothing is emitted for the value being overwritten.

The MIR dumped for `for row in rows: out = out + row + "\n"` (seed-interpreted MirLowering, both `SIMPLE_BOOTSTRAP` paths):

```text
c12 = Call rt_strcat_tagged(Copy out, Copy row)
c13 = Const "\n"
c14 = Call rt_strcat_tagged(Copy c12, Copy c13)
      Call rt_string_free(Copy c12)        # temp drop, d5a3bd7165b (2026-12-01)
out = Copy c14                              # old `out` value: no free
```

The 2026-12-01 temp-drop fix (`free_concat_operand`, `expr_dispatch.spl:2436`) already frees the chain's intermediate. Each row then retained one never-freed copy of the growing prefix: the old `out`.

Three facts keep a general drop-on-reassign from being a one-line fix:

1. `MirInstKind.Drop` is a no-op in LLVM codegen.
2. A text value is a `Copy` i64 word, so `val a = out` aliases it.
3. `rt_string_free` (`runtime_native.c:10909`) checks the registry and refuses shared cache and literal-intern strings. It cannot detect a second live holder.

## Fix: proven-unique accumulator release

`text_accum_release_v1(func)` runs once per lowered function, on the finished MIR. It emits `rt_string_free(L)` immediately before a self-append copy-back `L = Copy/Move(<rt_strcat_tagged result>)` only when all of these hold:

1. **Plain local.** `L` is a `LocalKind.Var` local typed `Opaque("str")`. Params, the return slot and temps never qualify.
2. **Fresh writes.** Every write of `L` is an `rt_strcat_tagged` result or a text literal `Const`, each through a temp that nothing else uses and that is defined earlier in the same block. A concat or literal hoisted out of a loop would be stored on every iteration, so it is refused. A literal is refused by `rt_string_free` (interned/shared, raw pointer or unregistered), so a free of one is a no-op.
3. **No escape before a later append.** A read of `L` that is not an argument of a runtime-origin (`MirCallOrigin.Runtime`) call to `rt_strcat_tagged`, `rt_string_char_count`, `rt_string_len` or `rt_text_eq_any` is an escape. A user function with one of these names never counts. Examples: a copy to another name, a call argument, a store, a closure capture, `Ret`, `rt_interp_cstr`.
   - `L` is disqualified when any release site can run after an escape: later in the same block, or in any block reachable from it, back edges included.
   - So `print(out)` inside the loop disables the release.
   - `consume(out)`, `sha256(out)` or `return out` after the loop do not: the escaped final value is never freed.
4. **Fail closed.** An unmodelled instruction or terminator kind leaves the whole function unchanged. Modelled: the scalar, memory, aggregate, call, `LoadGlobal`/`StoreGlobal`/`GlobalAddr`, `Drop` (counted as an escape) and `ResultMatchSemantic` (every operand counted as a read) kinds.
5. **Initialised.** The copy-back's block reads `L` earlier through an allowlisted call, so `L` is initialised wherever the free runs.

Why this cannot double-free or dangle: every value a release frees entered `L` fresh and was only read in place since, so it has no other holder. It leaves `L` at that release and never re-enters, so it cannot be freed twice.

What is covered:

| Form | Handled? |
|---|---|
| Loop accumulation, chains `out = out + a + b`, `+=` | yes |
| Conditional appends, several sites per loop | yes |
| Interpolation accumulators `s = "{s}{x},"` | yes |
| Class methods (`fn`/`me`) with a local accumulator | yes: same call site, `function_lowering.spl` after `end_function()`. Observed on boot path `""` only: under `SIMPLE_BOOTSTRAP=1` the spec harness lowers no class module |
| Accumulator inside a lambda body | **no**: lambdas finish at a separate `end_function()` (`switch_operators_calls.spl`, `lower_lambda_value_for_type`); not wired |
| Parameter accumulator (`fn f(out: text)`), or `var out = param` | **no**: the entry value belongs to the caller |
| Field `self.out = self.out + x` / `k.name = k.name + x` | **no**: not a local |
| Module global | **no** |
| Accumulator seeded from a call result | **no**: not a fresh write |
| Accumulator printed, pushed, passed or aliased where a later append can still run | **no** |

Anything not handled keeps today's leak and is never miscompiled.

`StringBuilderOpt` (`60.mir_opt`, still opt-in via `SIMPLE_MIR_STRING_BUILDER_OPT=1`, and not run at the default bootstrap level since `optimize_mir_level` returns at level <= 0) now accepts `rt_string_free(s)` inside a chain as the accumulator release. It drops the release with the chain, so the builder rewrite still applies to lowered code.

Hot path: one `rt_string_free` call per append: a registry erase plus `free`. It replaces retaining the whole prefix.

Compile time: one shape pass per function, cached and reused by three further linear walks. It returns at once when a function has no text `Var` local, or no copy of a concat result into one. Only then does it build the successor map once and walk the block graph, once per escape of a local that has a release site.

## Evidence

All runs used the Rust seed `/home/yoon/dev/simple/bin/local/simple` (seed rev `0ddecf0d828a`) interpreting the compiler source. Each ran under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`, serially. This is diagnostic MIR-level evidence. It is not native execution.

**Red to green:** `test/01_unit/compiler/mir/text_accum_release_spec.spl`.

- Before the pass: 8 examples, 4 failures. The 4 release examples fail with `expected 0 to equal 1/2`; the 4 keep examples pass.
- After the pass: 10/10 pass. Two examples were added with the reachability rule: escape after the last append, and the LLVM IR check.
- The LLVM IR example translates through `MirToLlvm` and counts 2 `call i64 @rt_string_free(i64 ...)`: the existing temp drop plus the release.
- Same-block rule, hand-edited MIR. The pass is undone and the copy-back's concat is moved to the entry block, so one value would be stored every iteration. The first version of the pass released it, a double free: 12 examples, 2 failures (this one and the class-method example). The final pass gives 0 releases there. The unhoisted control still re-derives 1 release.
- The class-method example (`fn render` releases; `me fill`, a `self.buf` field accumulator, does not) needs a caller, because methods are lowered only when called. It checks boot path `""` only. Under `SIMPLE_BOOTSTRAP=1` this harness lowers no function of a module that declares a class: 4 lowering errors, "unresolved method call". The pass cannot cause these errors: it runs after `end_function()` and never records an error.

**Mutations (each restored afterwards):**

| Mutation | Result |
|---|---|
| Ignore escapes and non-fresh writes | 4 keep examples FAIL |
| Skip the reachability check | 4 keep examples FAIL |

**Neighbouring specs, green after the change:**

| Spec | Result |
|---|---|
| `string_builder_opt_spec` | 19/19 on the final pass. New example: "drops the accumulator release that lowering put before the copy-back". The real-lowered chain example still rewrites with 0 frees. Before the sb change it failed. |
| `string_temp_drop_spec` | 12/12 on the final pass. The self-interpolation example now pins exactly one proven accumulator release plus temporaries only. |
| `string_builder_append_behavior_spec`, `string_builder_owner_collision_spec` | green (first version of the pass) |
| `tagged_text_concat_reassignment`, `compound_plus_assign_call_rhs`, `interpolation_array_render`, `mir_chained_text_methods`, `if_expr_text_merge_slot_type`, `tagged_text_extern_raw_operand`, `scalar_compound_reassign_not_array_merge` | green (first version of the pass) |
| `numeric_interpolation_abi_spec` (3 of 6 fail), `array_move_lowering_spec` (2 of 60 fail) | **pre-existing**: identical failures with the pass call disabled |

**Native fixture:** `test/fixtures/compiler/text_accum_release_native.spl`.

- 8,000 rows of 101 bytes, a conditional builder, and an alias case that must keep its value.
- The seed interpreter prints `len=808000 cond=12000 alias=true`, exit 0. That checks only the expected output.
- **AUTHORED-UNEXECUTED natively.**

## Unproven until the next bootstrap

- **Native RSS of the fixture.** Expected: far under 50 MB. The pre-fix shape measured 6.45 GiB (12-01 record).

  ```sh
  <s2>/simple native-build test/fixtures/compiler/text_accum_release_native.spl -o /tmp/tar
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 /usr/bin/time -f %M /tmp/tar
  ```

- **No use-after-free in a self-hosted build.** The proof is static, so a bootstrap of the compiler, which is full of such loops, is the real exercise. If a stage crashes in `rt_string_free` or prints corrupted text, set the pass aside first. The one-line opt-out is to delete the `text_accum_release_v1` call in `function_lowering.spl`.
- **The Cranelift lane.** It passes `rt_string_free` through like the temp drops (`cranelift_codegen_adapter.spl:2222`). It has not been run with this pass.

## Census: loop self-concat sites (heuristic)

The scanner is a line scan for `X = X + <text-ish>` / `X += <text-ish>` inside a `for`/`while`/`loop` body. It over-counts integer counters. Totals:

| Tree | Sites | Files |
|---|---|---|
| `src/compiler` | 830 | 288 |
| `src/lib` | 2,384 | 729 |

`self.X = self.X + ...` field sites in `src/compiler` number 489. Many of them are integer cursors. Field sites are not covered.

Top offenders on the compiler build path, by expected size:

| Site | Expected size | Covered by this fix |
|---|---|---|
| `src/compiler/80.driver/sif/sif.spl:80-83` `out = out + line + "\n"` (whole SIF text per module) | module interface | expected by rule (reads: concat + return); not dumped |
| `src/compiler/80.driver/sif/sif_origin.spl:44` `_so_digest` acc, `:57` serialize | all origin records per module | expected by rule (`sha256_text(acc)` is after the loop); not dumped |
| `src/lib/nogc_sync_mut/io/buffer.spl:409-423` `_bytes_to_text` per byte | one buffer/line | expected by rule; not dumped |
| `src/compiler/80.driver/driver_build/native_group_warm_route.spl:516-547` `content` | group route, capped at `NATIVE_GROUP_WARM_ROUTE_MAX_BYTES_V1` | expected by rule; not dumped |
| `src/compiler/80.driver/parse_dialect_identity_v1.spl:162` per-char word | one word | no: `words.append(current)` inside the loop. Bounded per word. |
| `src/compiler/80.driver/cache/tldr_summary_v1.spl:267,328`, `native_interface_slice.spl:351`, `native_prelower_object_key.spl:171` | one statement's continuation lines | bounded |
| `driver_native_surface_inspection_v1.spl`, `build_outcome.spl`, `llvm_support_matrix.spl` | diagnostics/reports | bounded |
| `src/compiler/10.frontend/core/ast_coverage_inventory.spl` MC/DC manifest | 1 MB, 7,986 rows | already rewritten to push+join (#13323) |

The full lists are in the session scratchpad and are not committed.
