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

## Separate defect found (not fixed here)

`ts.get(t.len() - 2)`, with `t` a 10-byte text and the expression inline in
the call, returns element 1 instead of element 8. Through a local
(`val k = t.len() - 2`) it is right, and so are `.at(...)` and `[...]`. It
happens on the seed interpreter and on Cranelift, before and after this
change. LLVM after this change is right. Likely an erased or boxed text-`len`
result reaching `rt_get` / `get` boxed twice. Needs its own record.

## Remaining gaps

- Name-only `get` (erased receiver) still relies on LLVM's incomplete vreg
  type map. An erased-receiver `.get(<untyped runtime-call result>)` can still
  pass a raw index, and a `BoxInt` index could be boxed twice. The same
  latent hazard already exists for `rt_contains`. Porting Cranelift's
  runtime-call stamps (`instr/body.rs`) to LLVM `build_vreg_types` is the real
  fix, after an audit of every int-dependent consumer of that map.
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
