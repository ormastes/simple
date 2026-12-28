# Native: an element of a `list` parameter is untagged twice

**Status:** CLOSED (P1) — verified 2026-12-28 on Stage-2 `stage2-84423ba4/simple` (`1a6d7cd03374`, LLVM): `list_element_in_tuple.spl` (`200 200 200 (200, 1)`), `list_param.spl` (`i64/u64/i32/u8:200|308|200 100|true|200`), and `list_param_element_erased_spec.spl` (5/5 PASS counting `rt_any_cast_int + rt_any_cast_int_checked`) all PASS (`blk_list_element_in_tuple` and `blk_stage2_with_fix` cleared; `1f26b7d7003` ancestor of `84423ba4377a`).
**Date:** 2026-12-23

```
fn at0(d: list) -> i64:
    d[0] as i64
print "{at0([200, 100, 8])}"      # rc.78 native-build: 25, seed: 200
```

| Use of `d[0]` or of `x` in `for x in d` | rc.78 `native-build` | Seed |
| --- | --- | --- |
| `d[0] as i64` | 25 | 200 |
| sum of `x as i64` over [200, 100, 8] | 126 | 308 |
| `"{d[0]} {d[1]}"` | `25 <value:0x64>` | 200 100 |
| `d[0] == 200` | false | true |
| `val v: i64 = d[0]` | 200 | 200 |

It is the same for `[i64]`, `[u64]` and, since the repair of `native_u8_array_insert_stores_an_eighth_2026-12-23`, for `[u8]`.
Text and f64 elements are right.

The index read decodes the element to an integer. The type of the expression stays `Any`, so the cast, the interpolation and the
comparison take the integer for a tagged word and untag it again if its low three bits are zero. `d.get(0)` and `d.last()` are right.

## After the first repair (#19904)

The element stays a tagged word typed `Any`, with the runtime-value mark, until one consumer decodes it. On release 60129293dd4
these consumers still took the word for a plain integer. All were silent: `-`, `*`, unary minus and compound assignment (eight times
too large), `match` on a number, fields, dict values, index and range bounds, joins of `if`, `elif` and `match`, `d[i][j]`,
f64 places, tuple members, `Some(d[0])`, method arguments, `.len()` of a row, `<` on texts. `E.C(d[0])` was refused.

Repaired in MIR lowering:

- `local_is_unbound_type_param_word` accepts `Any` with the runtime-value mark. The operators of a bare `T` then serve it. An
  `Any` without the mark is not a tagged word for lowering and takes the path it had.
- `decode_erased_word_v1` is the one decode in a typed place. A float or a text in an integer place stops the program with
  "list element is not an integer".
- `adapt_join_arm_v1` gives the arms of a join one form.
- Joins, `match` keys and `Some(x)` ask `local_is_list_element_word_v1`, not the wider test: a `T` bound from an enum payload is a
  plain word (`native_generic_enum_payload_returned_undecoded_2026-12-23`), and decoding it made right programs wrong.
- `rt_len` answers for a dict and the ordered `rt_any_*` compare two texts by content (C runtime and `core_any_ops.spl`). The Rust
  twins `rt_any_lt` and others still compare the words: open.
- Division and modulo by zero stop the program before the helper is called; `rt_any_div` and `rt_any_mod` themselves still answer 0.

### What the repair does not cover (measured on the branch after the merge with release 2f27e95dcbb)

Silent wrong values, on release as well unless the table says otherwise. `d` is `[200, 8, 48]`.

| Form | Native | Interpreter |
| --- | --- | --- |
| `fn pr(d: list) -> (i64, i64): (d[0], d[1])`, `pr(d).0` | 1600 | 200 |
| `val t = (1, (d[0], 2))`, `t.1.0`; `(d[0], [d[1], 2]).0` | 1600 | 200 |
| `"{t}"` for `t = (d[0], 1)` | (1600, 1) | (200, 1) |
| `match E.P(d[0]): case P(a): a` for a generic `enum E<T>` | 1600 | 200 |
| `val x = idt(d[0]); if x > 5: x - 1 else: 0` with a generic `idt<T>` | 1592 | 199 |
| `val s = d[0..2]; for x in s: t += x` | 0 | 208 |
| `if c: "a" else: d[0]`, a text arm beside a number | empty text | 200 |
| `if c: 1 else: d[0]` with `d[0]` a bool | 1 (release: 11) | true |
| `val t = ((d[0], 2), d[1])`, inner element after two destructurings | 1600 | 200 |
| `idt((d[0], 7)).0` with a generic `idt<T>`, `firstof([(d[0], 1)]).0` (release 21577677e0e gives the same) | 1600 | 200 |

`d[0] * 2` on `[u8]` elements is calculated as i64 (400), the interpreter wraps it to 144: the width of an element is not known here.

So compound assignment, unary minus and tuples of a `list` element with numbers or texts are repaired, but a tuple that has a declared type,
a nested tuple and a tuple printed as a whole are not.

The last row: #20231 repaired this form for tuples of texts, numbers and structs. Its `tuple_bound_call_result_v1` gives the result the MIR types of the argument's members, and there an element of a `list` and a
plain integer are both i64. The result needs the declared member types as well. With a float or a text element it prints an address. Out of 42
programs with an element in a tuple, native code gives 30 like the interpreter, the other 12 are this form with four shapes and three element types.

419 programs against the interpreter: release 2f27e95dcbb 204 right, the branch 357; 360 after the merge with release 21577677e0e.


Loud on the branch: a float element in an integer place. `var s = 0; s = d[0]` on `[1.5, 2.5]` stops with "list element is not an
integer" when it runs, not when it is compiled; release and the interpreter print 1.5. This is the one form that worked on release and does not work now. It was
accepted, because a float in an integer place is an error by the owner's decision of 2026-11-24.

The seed interpreter is the reference. `simple run` in the seed's JIT gives other wrong values for the same table, for example 320000
for `d[0] ** 2` in `int_shift`; that is not repaired here.

Outside `SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap` lowering refuses `d[0] + 1`:
"tagged Any addition requires the admitted core-c-bootstrap runtime owner". `--runtime-bundle` sets it. Row:
`native_list_add_needs_core_c_bundle_2026-12-23`.

Open, with their own rows: `native_option_of_any_payload_2026-12-23`, `native_nil_element_prints_empty_2026-12-23`,
`native_field_of_untyped_object_reads_slot_zero_2026-12-23`. Crypto functions of `src/lib` that still declare `list` parameters
(tls12_prf, rsa_pkcs1, ml_dsa and others) read right with this lowering; a declared `[u8]` is still cheaper.

## An element that a closure captures (found at the release merge, 2026-12-23)

`val n = d[0]; val f = \k: n + k; f(3)` gave 35 for 7 in native code: the copy that a closure keeps of a captured variable had no
mark, so the tagged word was used as a number. A closure passed to `fn(i64) -> i64` gave 112 for 14: its result, a tagged word, was
returned as the plain integer. The copy takes the mark, and the result is decoded for the declared return type. The first fault is
older for a bare `T` (`val y = xs[0]; val g = \k: y` in a generic function). Fixture `list_closures`.
