# Seed native-build: `[text].get(i)` returns None for i >= 1

Status: FIXED for statically-Array `.get` (2026-12-09, branch `work/text-array-get-index-20261209`); erased-receiver `get` heuristic, see Remaining gaps, P1 (db row `BUG-SEED-NATIVE-TEXT-ARRAY-GET-INDEX1-NONE-20261209`). Found 2026-12-09 while measuring the HIR stage hand-off follow-up
(`hir_pool_worker_store_stacked_on_lowering_scope_2026-12-09.md`); worked
around there by direct indexing.

## Repro

Rust seed `c688899df5f4d1b1` (`seed-rt/simple`), `native-build --backend llvm
--runtime-bundle core-c-bootstrap --mode dynload --source src/lib
--entry-closure`, tree release/1.0.0 `cc69c198833` + #15590:

```simple
fn main():
    var f: [text] = []
    f.push("x")
    f.push("y")
    print("get0={f.get(0) ?? \"<none>\"} get1={f.get(1) ?? \"<none>\"} some1={f.get(1).is_some()} idx1={f[1]}")
    val g: [text] = ["p", "q"]
    print("lit get1={g.get(1) ?? \"<none>\"}")
```

Output:

```
get0=x get1=<none> some1=false idx1=y
lit get1=<none>
```

Expected `get1=y`, `some1=true`, `lit get1=q`. Index 0 and `f[1]` are right.

## Impact

A stage2 built by the seed from code that reads a header with
`fields.get(i) ?? ""` silently took the "absent" branch: every HIR pool
hand-off of the follow-up was refused (`stage hand-off unreadable`, 263/263
rows PASS+UNCACHED on test_runner_new) while the interpreter spec passed
13/13 on the seed and a stage2-built native probe of the same code passed.
Any seed-built code using `.get(i)` on a `[text]` with i >= 1 is affected.

## Not done

Not root-caused (seed native lowering of `Array.get` vs the runtime's
tagged-Option layout is the first place to look); not checked for element
types other than `text`.

The repro links the C runtime bundle (`core-c-bootstrap`), so the fault may
be the C `rt_get` / `rt_array_at` Option path rather than the seed's
lowering. Compare `array_get_contract_drift_crypto_2026-10-18` (db row
`array_get_contract_drift_crypto_2026-10-18`, same `.get` Option contract,
fixed on ARM64). A fix lane should also test `[i64]` and struct elements.

## Root cause (2026-12-09)

The fault is in the seed LLVM codegen, not the runtime. Both runtime twins'
`rt_get` (C `src/runtime/runtime_native.c`, Rust
`runtime/src/value/collections.rs`) read the index as a TAGGED RuntimeValue:
`(idx & 7) == INT(0)`, then `idx >> 3`. Both twins' `rt_at` / `rt_array_at`
read a RAW i64.

Since 2026-11-09, array `.get(i)` no longer goes through `lower_index_expr`,
which boxed the index. It takes the generic method path instead, and MIR emits
`MethodCallStatic "Array.get"` with a raw index. The LLVM tables sent that to
`rt_get` without boxing, so the binary did `mov w1, #0x1` straight into
`rt_get`. With INT tag 0, a raw 0 is a valid tagged 0. A raw 1..7 fails the
tag test and returns None. A raw 8 passes the tag test and reads element 1, a
wrong value rather than None.

The C `rt_get` / `rt_array_at` Option path is correct, so the C-bundle
suspicion is refuted: the Cranelift build against the same C bundle was
already right.

Cranelift boxes the index in codegen (`box_dict_key`), which works because its
vreg type map stamps runtime-call results. LLVM's `build_vreg_types` leaves
`rt_array_len` and `rt_typed_words_i64_at` results untyped and types `BoxInt`
dests as I64. A static-int boxing gate on LLVM therefore missed
`xs.get(xs.len() - 1)` and `xs.get(idxs[0])`: a first fix attempt with that
gate still read element 1 for both. It could also double-box a `BoxInt`
value.

Fix (`codegen/llvm/functions.rs`, `functions/calls.rs`):

- **Statically-Array `get` goes to `rt_at`.** This covers `MethodCallStatic`
  `Array.get` / `Array_dot_get`, `BuiltinMethod ("Array","get")` and the
  qualified `Call "Array.get"`, through `llvm_get_owner_is_array`. `rt_at` is
  the same operation as `.at(i)` and takes the raw index, so no boxing or
  type-map lookup is involved. `rt_at` was added to `qualified_runtime_arity`
  (2 args). Without that, the qualified `Array.get` fell through to an
  undefined `@Array.get`, which the IR test caught.
- **Name-only `get` keeps `rt_get` on an erased receiver.** This covers
  `MethodCallStatic "get"` and the bare `Call "get"`, for text, dict, tuple
  or unknown receivers. A statically-int index is boxed through `rt_value_int`
  (`llvm_rt_arg_is_tagged_value`, as for `rt_contains`). This is a heuristic
  that depends on the vreg type map; see Remaining gaps.

## Evidence (aarch64 Linux)

The red runs used a seed built from release/1.0.0 `45244853bbc`. The green
runs used a seed built from the fix commit on release/1.0.0 `9fca80a6bd6`.
Both seeds were built with `cargo build --release -p simple-driver --features
llvm --bin simple`. Each program was built with `native-build --source src/lib
--entry-closure`.

The test programs:

- The matrix covers `[text]`, `[i64]`, `[f64]`, struct and class arrays, at
  indices 0, 1, last, past-the-end and -1, plus `get(8)` on 9 elements. It
  also uses variable, `i + 1`, `i32`, `[T]`-parameter and field receivers.
- The shapes program covers a `for` loop variable, a `while` counter,
  `len() - 1`, a struct-field index, a function return, an `[i64]` element, a
  dict value and an Option-unwrapped element.

| lane | text | i64 | f64 | struct | class | get(8) / 9 elems | len()-1, [i64] elem |
|---|---|---|---|---|---|---|---|
| LLVM + C bundle (`core-c-bootstrap`), before | idx 0 only | idx 0 only | idx 0 only | idx 0 only | idx 0 only | element 1 (wrong) | element 1 (wrong) |
| LLVM + Rust runtime (`host-gpu-native-all`), before | idx 0 only | idx 0 only | idx 0 only | idx 0 only | idx 0 only | element 1 (wrong) | element 1 (wrong) |
| LLVM, both bundles, after | right | right | right | right | right | element 8 | element 8 |
| Cranelift + C bundle, before and after | right | right | right | right | right | element 8 | element 8 |
| seed interpreter, before and after | right | right | right | right | right | element 8 | element 8 |

How to read the table:

- "idx 0 only" means index 0 hits and every other in-range index answers None
  (`some1=false`).
- Out-of-range and negative indices answer None on every lane, before and
  after.
- After the fix, the matrix and shapes outputs are byte-identical across LLVM
  with the C bundle, LLVM with the Rust runtime, and Cranelift.
- On the unfixed seed, `.at(i)` was already right on LLVM for every shape. That
  is why `Array.get` was routed there.
- Typed `Dict.get(int)` and `contains` probes were correct before and after.

The Rust-runtime lane linked the 2026-12-07 `libsimple_native_all.a` archive.
The Rust `rt_get` / `rt_at` it contains are unchanged on this branch.

Tests:

- **Rust IR tests** in `codegen/llvm/functions/calls.rs`:
  - `array_get_routes_to_raw_index_rt_at_on_every_llvm_dispatch_path` covers
    four Array paths, each with a literal index and with an
    `rt_array_len - 1` index.
  - `erased_get_boxes_static_int_index_for_rt_get` covers name-only
    `MethodCallStatic` and the bare `Call`.
  - Both were RED on unfixed codegen (all 10 cases). Every Array path called
    `rt_get`, and the erased paths passed `i64 %v12` raw. Both are GREEN after
    the fix.
  - `cargo test --features llvm --lib codegen::llvm` gives 62 ok / 5 failed.
    The same 5 fail on the unfixed base: rv32 layout and cast, the coverage
    probe, `interp_call_f64_arg` and `bare_bytes_leaf`.
- **`test/01_unit/bugs/seed_llvm_array_get_tagged_index_spec.spl`** (8/8) pins
  the value contract for every element type and index shape. It runs on the
  interpreter, which was right before and after, so the sspec engine probe
  cannot reach the LLVM native-build lane. The IR tests and the native matrix
  above carry the red/green evidence.
- **Existing specs** are green: `array_get_optional_spec` 6/6,
  `lib/common/array_get_option_spec` 6/6, `module_var_array_get_method_spec`
  5/5.
  - The spec runner was `bin/local/simple`, a 2026-12-07 Rust seed of 55214880
    bytes. This host has no deployed pure-Simple binary.

## Review fix: only an INT index is boxed for `rt_get` (2026-12-09)

Fable's review of `dad90f1412d` found that the erased-`get` boxing went
through `build_wrap_membership_needle`, which also boxes F32/F64. Dict float
keys are stored raw (`mir/lower/lowering_expr_method.rs`, dict `set`/`insert`
arm), so an erased-receiver `d.get(x)` with an f64 `x` stopped hitting.

`llvm_rt_arg_is_tagged_value` now takes the arg's static type and boxes an
`rt_get` index only when it is an int, matching Cranelift's `box_dict_key`
`key_is_int` gate. `rt_contains` is unchanged.

Native repro: `fn look(d, k: f64) -> text: d.get(k) ?? "<none>"` over a
`Dict<f64, text>`. Expected: `erased get=one-half`.

| seed | LLVM | Cranelift |
|---|---|---|
| base `45244853bbc` | hit | not run |
| `dad90f1412d` | miss (`<none>`) | hit |
| gated | hit | hit |

The IR test `erased_get_keeps_f64_index_raw_for_rt_get` failed before the gate
(`call i64 @rt_get(i64 %v01, i64 %box_float)` on both erased paths) and passes
after. `cargo test --features llvm --lib codegen::llvm` gives 63 ok / the
same 5 pre-existing failures. The matrix, shapes and side probes on the gated
seed are byte-identical to the previous green run on both bundles.

## Separate defects filed (not fixed here)

- `cranelift_inline_text_len_array_get_raw_index_2026-12-09.md` (P1): inline
  `ts.get(t.len() - 2)` returns Some(e1) on the seed interpreter/JIT and on
  Cranelift. This is the raw-index-into-`rt_get` signature: Cranelift's
  `key_is_int` misses the untyped inline text `len()` result. It is NOT double
  boxing; double boxing would give None for 8.
- `erased_receiver_get_untyped_runtime_index_raw_2026-12-09.md` (P2): on an
  erased receiver, an untyped runtime-call result used as the index still
  reaches `rt_get` raw. FIXED 2026-12-09 on `work/cranelift-inline-get-20261209`.

## Remaining gaps

- Erased-receiver `get` still relies on the backend vreg type maps (filed
  above). LLVM types `BoxInt` dests as I64, so a `BoxInt` int index into an
  erased `get` could be boxed twice. The same latent hazard exists for
  `rt_contains`.
- An `any`-typed index that is already tagged, passed into a typed array
  `.get`, was accidentally right through `rt_get` and is now wrong through
  `rt_at`. This matches `.at`'s existing contract (raw index), and `any` is
  confined to unsafe code.
  Update 2026-12-09: the same misread also hits ordinary safe code, because
  a lambda parameter (`\k: ts.get(k)`) or an untyped parameter carries a
  tagged index; filed as
  `llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md` (P1),
  FIXED 2026-12-09: LLVM now also keeps `rt_get` for an untyped index.
  Cranelift keeps `rt_get` for an untyped index
  (`cranelift_inline_text_len_array_get_raw_index_2026-12-09.md`).
- Cranelift's tagged-key list also has `rt_index_get`, `rt_dict_remove`,
  `rt_collection_remove` and `rt_unwrap_or_value`. These were not probed on
  LLVM.
- A stage2 built by an unfixed seed carries the bug until the seed is
  redeployed.

## Census (grep estimate, 2026-12-09)

Integer-shaped `.get(` arguments: a literal, or a name such as
`i`/`j`/`idx`/`index`/`pos`/`*_idx`, or `i +/- n`.

| tree | all `.get(` | literal int | int-named |
|---|---|---|---|
| src/lib | 2705 | 265 | 426 |
| src/app | 816 | 51 | 144 |
| src/compiler | 871 | 10 | 75 |

These are upper bounds. Most receivers are not arrays:

- `Dict<i64, _>.get(k)`: MIR already boxes the key, so it is unaffected.
- User methods named `get`: `AttributeStoreV1.get(idx)`, the typed
  compression buffers and SIMD vectors. These are not `rt_get`.
- `text.get(i)` (`symbol_analyzer.spl`) takes the name-only `rt_get` path. A literal index is boxed after this change; this was not run natively. `rt_get` forwards text
  receivers to `rt_index_get`, which also requires a tagged index.

Spot-checked receivers in src/compiler: `enum_pattern_totality_v1.spl:305,309`
(Dict), `expr_attr_switch.spl:435,502,570` (user class method) and
`interpreter/value.spl:496` (Dict element). Native array `.get(int)` is rare
in the bootstrap closure, which matches the expectation; most real array
exposure is in src/lib and src/app.

## Follow-Up C Runtime Verification (2026-12-09)

- **C runtime (`src/runtime/runtime_native.c`)**: Verified `rt_get` / `rt_at` / `rt_array_at` Option contract for `[text]`, `[i64]` (including sentinel `3` and index >= 8), `[u64]`, and `[Struct]`, and fixed `rt_get` tuple handling (`RT_CORE_ARRAY_FLAG_TUPLE` -> `rt_tuple_get` / `rt_core_nil()`).
- **C selfcheck (`src/runtime/test/rt_array_get_option_selfcheck.c`)**: `PASS rt_array_get_option_selfcheck checks=52`.
- **Simple prevention spec (`test/01_unit/bugs/array_get_option_elements_prevention_spec.spl`)**: `4/4` passed in `--mode=interpreter` covering `[text]`, `[i64]`, `[Struct]`, and `[Class]` elements.
