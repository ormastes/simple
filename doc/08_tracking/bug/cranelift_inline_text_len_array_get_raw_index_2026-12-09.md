# Cranelift / JIT: `ts.get(t.len() - 2)` inline reads the wrong element

Status: FIXED 2026-12-09 on branch `work/cranelift-inline-get-20261209`, P1
(db row `BUG-CRANELIFT-INLINE-TEXT-LEN-ARRAY-GET-RAW-INDEX-20261209`).
Found 2026-12-09 while fixing
`seed_native_text_array_get_index1_none_2026-12-09.md`. See "Fix" below.

## Repro

Reproducer (Fable): `.../scratchpad/fbr-arrget/inl.spl`. Its content:

```simple
fn show(label: text, o: text?):
    if val v = o:
        print "{label}=Some({v})"
    else:
        print "{label}=None"

fn main():
    val ts = ["e0", "e1", "e2", "e3", "e4", "e5", "e6", "e7", "e8", "e9"]
    val t = "0123456789"
    show("inline_text_len", ts.get(t.len() - 2))
    val k = t.len() - 2
    show("local_text_len", ts.get(k))
    show("inline_arr_len", ts.get(ts.len() - 2))
    show("inline_text_len_m9", ts.get(t.len() - 9))
    show("inline_text_len_m7", ts.get(t.len() - 7))
    show("at_inline", ts.at(t.len() - 2))
    val xs = [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
    val r = xs.get(t.len() - 2)
    if val q = r:
        print "int_inline=Some({q})"
    else:
        print "int_inline=None"
```

Measured 2026-12-09 on aarch64 Linux with a seed built from
`work/text-array-get-index-20261209`:

| lane | inline_text_len | local | inline_arr_len | m9 | m7 | at_inline | int_inline |
|---|---|---|---|---|---|---|---|
| seed `run` (interpreter / JIT script entry) | Some(e1) | Some(e8) | Some(e8) | None | None | Some(e8) | Some(11) |
| Cranelift native + C bundle | Some(e1) | Some(e8) | Some(e8) | None | None | Some(e8) | Some(11) |
| LLVM native + C bundle | Some(e8) | Some(e8) | Some(e8) | Some(e1) | Some(e3) | Some(e8) | Some(18) |

Expected: `inline_text_len`, `local` and `inline_arr_len` give Some(e8); m9 gives
Some(e1) and m7 gives Some(e3); at_inline gives Some(e8); int_inline gives
Some(18). The LLVM row is right.

Fable reproduced the same wrong rows on `bin/local/simple`, a 2026-12-07 seed,
with `SIMPLE_JIT_SCRIPT_ENTRY=1` and with `SIMPLE_JIT_SCRIPT_ENTRY=0`.

## Diagnosis (superseded: see "Root cause" below)

This is the raw-index-into-`rt_get` signature, not double boxing. A raw 8
decodes as element 1, and raw 1 or 3 fail the INT-tag test and return None.
Double boxing would give None for 8.

Cranelift's `box_dict_key` boxes the `rt_get` index only when `key_is_int`
(`codegen/instr/closures_structs.rs`). The inline text `len()` result
(`t.len() - 2`, with `t` text) is apparently not typed int in Cranelift's vreg
map, so the raw word reaches `rt_get`. Through a local, the index is typed
int. `.at` and `ts.len()` take paths that are right.

## Likely fix (superseded: see "Fix" below; an unconditional `rt_at` misreads a tagged untyped index)

Route Cranelift's statically-Array `get` (`("Array", "get")` in
`codegen/instr/methods.rs` and the name tables) to the raw-index `rt_at`, as
the LLVM fix did (`llvm_get_owner_is_array`). `rt_at` is the same operation
as `.at(i)`, so no boxing and no type-map lookup are needed. Check the
interpreter / JIT script-entry path separately, because the `run` lane shows
the same answer.

## Root cause (confirmed 2026-12-09)

There is one defect, in Cranelift codegen, shared by the JIT and Cranelift
native. The tree-walking interpreter was right throughout:
`SIMPLE_EXECUTION_MODE=interpret` gives every row of the expected column. The
`run` row in the table above is the default lane, which is the Cranelift JIT
(`[engine-receipt] engine=cranelift-jit requested=jit demoted=no`).

The MIR for the inline form is:

```
MethodCallStatic { dest: v19, receiver: v17, func_name: "str.len", args: [] }
ConstInt { dest: v20, value: 2 }
BinOp { dest: v21, op: Sub, left: v19, right: v20 }
MethodCallStatic { dest: v22, receiver: v15, func_name: "Array.get", args: [v21] }
```

`build_vreg_types` (`codegen/instr/body.rs`) had no arm for a builtin length
call such as `str.len`. A `BinOp` takes its type from its left operand, so v21
stayed untyped. (`builtin_method_result_type` stamps `str.len` as I64, but only
at codegen time, after the pre-pass already left v21 untyped.) `Array.get` then
went to `rt_get` with the raw word, because both of its boxing gates depend on
the map: `box_dict_key`/`key_is_int` in `closures_structs.rs`, and
`wrap_value` in `methods.rs`. `rt_get` reads a TAGGED index (`raw >> 3`). So 8
read element 1, 1..7 failed the INT-tag test and answered None, and 16 (past
the end) read element 2. Through a local, the `Load` carries the declared type
I64, which is why only the inline form failed. `ts.len()` lowers to
`Call rt_array_len`, which the map already typed.

The same untyped result reached the erased-receiver `get` (`fn f(d, s: text):
d.get(s.len() - 2)`), so an erased array read e1 and an erased `Dict<i64, _>`
looked up the wrong key.

## Fix

The final fix moves the decision out of both backends and into MIR
lowering. It supersedes a first, backend-only attempt that gated `rt_at` on
the Cranelift/LLVM vreg type maps. That attempt was rejected in review: the
maps are lossy. A user method's i64 return, a trait method and an imported
function's return all look untyped there, so `ts.get(c.at())` still read
element 1.

- **`lower_method_call_expr_with_generics`**
  (`mir/lower/lowering_expr_method.rs`) decides `.get(i)` from the index's
  HIR type, which is complete at that point. It does this when the receiver
  is an array, or is erased (`ANY`) and not a dict:
  - array receiver, int-typed index: `Call rt_at(xs, i)`, with the raw index;
  - array receiver, any other index: `Call rt_get(xs, k)`, index as-is (an
    untyped or lambda parameter already holds a tagged value);
  - erased receiver: `Call rt_get(d, boxed)`. The index is boxed by its HIR
    type (`box_runtime_key_by_hir_type`, shared with the typed-dict `get`):
    ints are boxed and floats stay raw.
- **Both backends map those calls as-is.** The backend changes from the
  first attempt are reverted, so `codegen/llvm/**`, `closures_structs.rs`,
  `methods.rs`, `calls.rs` and `common_backend.rs` match release/1.0.0.
- **Integer `n.max(k)` / `n.min(k)` / `n.clamp(..)`** now decode an untyped
  argument to the receiver's int type before the raw compare.
  `3.max(k)` with k = 8 returned 64, and `ts.get(n.max(k))` then read past
  the end.
- **Kept from the first attempt:** Cranelift `build_vreg_types` types the
  text `len` family and the `rt_dict_len` / `rt_tuple_len` results as I64.
  `get` no longer needs this. `xs.contains(t.len() + 8)` still does, because
  the `rt_contains` needle is still boxed by the vreg map. That is filed for
  LLVM as `llvm_array_contains_needle_boxed_by_vreg_type_2026-12-09.md`.

## Evidence (aarch64 Linux)

The evidence below is for the first, backend-only attempt. The final MIR fix
is measured over every matrix, including the review probes, in
`llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md` § Evidence.

Both seeds were built with `cargo build --release --bin simple --features
llvm`. The before seed is release/1.0.0 `f49dc387f90`; the after seed is the
fix commit. Native programs were built with `native-build --source src/lib
--entry-closure --backend cranelift|llvm`.

The P1 matrix has 69 rows. It covers element types text, i64, f64, struct and
class; index shapes inline `t.len()-k`, through a local, `ts.len()-k`, an
`[i64]` element, `.at`, past the end (16) and negative; `Dict<i64, text>`
and `Dict<f64, text>` lookups; erased-receiver `get` with typed parameters;
and indices from a dict value, a `??`, a function return, a generic, a struct
field, a tuple element, a `for` variable and `byte_len`.

| lane | before (rows differing from interpreter) | after |
|---|---|---|
| interpreter | reference | reference |
| Cranelift JIT | 17 | 0 |
| Cranelift native | 17 | 0 |
| LLVM native | 0 | 0 |

After the fix, stdout is byte-identical on all four lanes (one md5). The 17
rows before were the inline `len()-2` and `len()-7` shapes for every element
type, `+6` (past the end) reading element 2, and `byte_len() - 2`.

A second probe checked other consumers of the typed result on the JIT, before
and after, against the interpreter: `char_count`, `length`, `d.len()`,
`tp.len()` as an index; `==`, `<`, `>` and an untyped `==`; `contains`,
`has`, `d[...]`, `xs[...]`, `??`, interpolation, arithmetic, `remove`,
`slice`, `substring`, a range bound, a dict value and `.to_text()`/`.max()`.
No row that matched before differs after. Fixed as a side effect:
`xs.contains(t.len() + 8)` was false on the JIT and is now true.
The 22 `src/app/test/*_probe.spl` give the same JIT output before and after,
except the new probe (FAIL to PASS) and noise: timings, the hash order of
`[engine-demotion]` symbol lists, and a digest of the running binary.

The full `cargo test --release -p simple-compiler` run shows 53 failing tests
after the fix. All 53 also fail on base `f49dc387f90`, so the fix adds no new
failure. They are interpreter, native_project and contract tests.

These tests were red before the fix and are green after it:

- `src/compiler_rust/compiler/tests/seed_jit_inline_text_len_array_get_index.rs`
  (JIT, source level, bitmask per shape). Before (first 12 text bits): text 3119, i64 7. After: 0, 0.
- `build_vreg_types_types_builtin_len_results_as_i64` (`codegen/instr/body.rs`).
- `test/01_unit/bugs/cranelift_inline_text_len_array_get_spec.spl` via the
  probe `src/app/test/cranelift_inline_text_len_array_get_probe.spl`. Before:
  the JIT arm reported `FAIL text.inline,...` (22 shapes), and the interpret arm
  passed. After: both pass.

## Remaining gaps (LLVM only, not changed here)

The probe file for these shapes is kept separate from the P1 matrix, because
these rows differ on LLVM before and after the fix:

- **Erased receiver, inline text-len index.** `fn f(d, s: text):
  d.get(s.len() - 2)` reads e1 on LLVM. This is the filed P2,
  `erased_receiver_get_untyped_runtime_index_raw_2026-12-09.md`, now FIXED
  on this branch: MIR lowering boxes the index from its HIR type.
- **Statically-Array `get` with an untyped (tagged) index on LLVM.**
  `fn g(xs: [text], k): xs.get(k)`, a lambda `\k: ts.get(k)`, and
  `for k in ks: xs.get(k)` with `ks` untyped. LLVM answers None for 8 and 3,
  and reads e8 for 1. LLVM routes every `Array.get` to the raw-index `rt_at`
  (#15669), but these indices arrive tagged. Interpreter, JIT and Cranelift
  are right. Filed as
  `llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md`, now FIXED
  on this branch: MIR lowering keeps `rt_get` for an index whose HIR type is
  not int.
