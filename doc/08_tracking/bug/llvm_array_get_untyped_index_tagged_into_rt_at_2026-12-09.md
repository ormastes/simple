# LLVM native: `Array.get` with an untyped index reads a tagged word as a raw index

Status: FIXED 2026-12-09 on branch `work/cranelift-inline-get-20261209`, P1
(db row `BUG-LLVM-ARRAY-GET-UNTYPED-INDEX-TAGGED-INTO-RT-AT-20261209`).
Found 2026-12-09 while fixing
`cranelift_inline_text_len_array_get_raw_index_2026-12-09.md`.

## Repro

```simple
fn g(xs: [text], k) -> text:
    xs.get(k) ?? "<none>"

fn h(xs: [text], ks) -> text:
    var acc = ""
    for k in ks:
        acc = acc + (xs.get(k) ?? "<none>") + ","
    acc

fn main():
    val ts: [text] = ["e0", "e1", "e2", "e3", "e4", "e5", "e6", "e7", "e8", "e9"]
    print "untyped_param8={g(ts, 8)}"
    print "untyped_param3={g(ts, 3)}"
    val ks: [i64] = [8, 1, 3]
    print "erased_for={h(ts, ks)}"
    val f = \k: ts.get(k) ?? "<none>"
    print "lambda8={f(8)}"
```

| lane | untyped_param8 | untyped_param3 | erased_for | lambda8 |
|---|---|---|---|---|
| interpreter, Cranelift JIT, Cranelift native | e8 | e3 | e8,e1,e3, | e8 |
| LLVM native + C bundle (tip `f49dc387f90`) | `<none>` | `<none>` | `<none>,e8,<none>,` | `<none>` |

Measured on aarch64 Linux. Index 1 reading e8 is a silent wrong element, not
just a miss.

## Diagnosis (confirmed by measurement)

#15669 routes every statically-Array `get` on LLVM to the raw-index `rt_at`
(`llvm_get_owner_is_array`). An index whose static type is erased holds a
TAGGED RuntimeValue: an untyped parameter, a lambda parameter, or an element
of an untyped collection. So `rt_at` reads tagged 8 as 64 (None) and
tagged 1 as 8 (e8).

#15669 caused it. A seed built from its parent `7236c39c0b6`
(`cargo build --release --bin simple --features llvm`) answers these rows
right on LLVM native, because it sent them to `rt_get` with the tagged
index: `untyped8=e8 untyped3=e3 untyped1=e1`, `erased_for=e8,e1,e3,<none>,`,
`lambda8=e8`. That parent seed is wrong on the shapes #15669 fixed: `idxs[0]`
gives e1, `ts.len() - 1` gives None, and `t.len() - 2` gives e1. Each seed
had half the rows right.

## Fix

The LLVM backend now uses the same rule as Cranelift:

- **`llvm_array_get_index_is_raw_int`** (`codegen/llvm/functions.rs`) gates
  `rt_at`. A statically-Array `get` goes to the raw-index `rt_at` only when
  its index is int-typed. Any other index keeps the tagged-index `rt_get` and
  is passed as-is. This applies at all three sites: `MethodCallStatic`,
  `BuiltinMethod`, and the qualified `Call` table in `functions/calls.rs`.
- **LLVM `build_vreg_types`** now types the raw int results that an index can
  come from. It uses two helpers shared with Cranelift (`codegen/instr/body.rs`).
  `raw_int_runtime_call_result` covers the `rt_array_len`, `rt_len`,
  `rt_dict_len` and `rt_tuple_len` Calls and the `rt_typed_words_*` /
  `rt_typed_bytes_u8` accessors. `builtin_int_method_result` covers text
  `len`/`length`/`byte_len`/`char_count`, numeric `to_int`/`to_i64`/
  `to_i32`/`to_u32`, and integer `min`/`max`/`abs`/`clamp`. Both
  are owner-gated. So `xs.get(xs.len() - 1)`, `xs.get(idxs[0])` and
  `ts.get(t.len() - 2)` stay on `rt_at`. The erased-receiver `get` now boxes
  those indices for `rt_get`, which also fixes the P2
  `erased_receiver_get_untyped_runtime_index_raw_2026-12-09.md`.
- **The #15669 `rt_get` rule is unchanged.** A known int index is boxed and a
  float index stays raw (`erased_get_keeps_f64_index_raw_for_rt_get` stays
  green).

## Evidence (aarch64 Linux)

The table counts wrong output lines out of the 76 lines of the extended
matrix. The matrix is the 69-row P1 matrix plus untyped param, lambda param,
`for` over an untyped collection, `[i64]` element, `len() - 1` and inline
`t.len() - k`.

| seed | JIT | Cranelift native | LLVM native |
|---|---|---|---|
| pre-#15669 `7236c39c0b6` | 18 | 18 | 49 |
| tip `f49dc387f90` | 18 | 18 | 4 |
| fix | 0 | 0 | 0 |

After the fix, all four lanes give one md5 on the extended matrix, on the
erased-receiver probe and on the mixed-consumer probe. The probe
`src/app/test/cranelift_inline_text_len_array_get_probe.spl`, built natively
with `--backend llvm`, reports `FAIL erased.arr.inline,...,untyped.index8,...`
at the tip and PASS after.

These LLVM IR tests in `codegen/llvm/functions/calls.rs` were red at the tip
and are green after:

- `array_get_with_untyped_index_keeps_tagged_rt_get` (4 dispatch shapes).
- `erased_get_boxes_runtime_len_and_element_indices` (10 shape x index rows).

`array_get_with_int_typed_index_calls_raw_rt_at` (24 rows) and the existing
#15669 tests stay green. `cargo test --release -p simple-compiler --features
llvm --lib -- codegen::` shows 5 failures. The same 5 fail on base
`f49dc387f90`: an rv32 layout test, the core-C coverage probe, an
interp-call f64 signature test, an rv32 cast test, and a bytes-leaf binding
test.

## Index-source probe

The gate makes LLVM depend on its type map, so a raw producer that LLVM leaves
untyped would regress. The first gated build regressed `ts.get(n.max(3))`
and `ts.get(u64s[0])` on LLVM. Both are fixed by the helpers above. The
`n.max(3)` row was also wrong on JIT and Cranelift at the tip, and is fixed on
both. The 16-row probe covers range `for`, a lambda capture, `to_int`, i32,
`as i64`, `%`, unary minus, `max`, `index_of`, a `match` payload, `self.field`,
a struct field, `[u32]`/`[u64]` elements, `char_count` and text `to_int`. It is
identical on all lanes except `s.to_int` and `s.cast` on LLVM. Those two
give None on every seed, because LLVM `f64.to_int()` returns the IEEE bits.
That is a separate P1, `llvm_f64_to_int_returns_ieee_bits_2026-12-09.md`.

## Reproducer carriers

The engine-probe spec cannot drive an LLVM native build. The reproducers for
the LLVM lane are therefore:

- the LLVM IR tests above, red at the tip and green after;
- the native matrices run with `--backend llvm`.

The close-evidence specs pin the same shapes on the interpreter and JIT
(`cranelift_inline_text_len_array_get_spec.spl`, untyped, lambda and `for`
rows) and the #15669 element-type and index-shape rows
(`seed_llvm_array_get_tagged_index_spec.spl`, which runs in-process and also
names the LLVM IR tests as its native carrier).

## Remaining

LLVM still types a `BoxInt` dest as I64, although its value is tagged. A
`BoxInt` that reached an `Array.get` index would go to `rt_at`, as it did
before this fix. No MIR shape measured here does that. The latent hazard is
listed in the remaining gaps of
`seed_native_text_array_get_index1_none_2026-12-09.md`.
