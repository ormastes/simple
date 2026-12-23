# Self-hosted HIR interpreter: a narrow cast or store keeps the wide value

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-22

`256 as u8` was 256, and `var a: u8 = n` with `n = 300` kept 300. `Value.Int` has no width, and nothing narrowed it at a cast or at a slot. Results of arithmetic were fixed separately in `selfhosted_signed_narrow_int_no_wrap_2026-12-22`.

## Rule implemented

- A cast from an integer wraps at the target's width. A cast from a float truncates toward zero, saturates at the target's bounds, and gives 0 for NaN. The seed interpreter and JIT agree on both for every narrow type.
- A value stored in a narrow slot is wrapped, as native code does: local, field, element, module variable, constructor argument, field default, call argument, return value, push, dictionary value, destructuring target.
- `[0 as u8]` and `[0 as u8; n]` are `[u8]`, as if declared so. This is a decision of 2026-12-22; it applies to HIR lowering, so native builds follow it.
- A literal that does not fit is refused with E1003 in a declared or inferred slot, and as the operand of `+=`, `-=`, `*=`, `/=` and `%=`.
- The operand of a bit or shift assignment is a pattern or a count, so its literal is not checked. No lane parses `^=`, `|=`, `&=`, `<<=` or `>>=` today.

## Stricter than both seed lanes, by decision of 2026-12-22

One rule for local, element and field, declared or inferred, is easier to understand than an exception.

| program | seed interpreter | seed JIT | self-hosted |
|---|---|---|---|
| `var xs = [0 as u8]`, `xs[0] = 256` | E1003 | E1003 | E1003 |
| `var x = 1 as u8`, `x = 256` | E1003 | E1003 | E1003 |
| `var xs = [0 as u8; 3]`, `xs[1] = 256` | 256 | 0 | E1003 |
| `xs: [u8]`, `xs[0] += 258` from 0 | 2 | 2 | E1003 |
| `var xs = [0 as u8]`, `xs[0] += 258` | 258 | 2 | E1003 |
| `x: u8`, `x += 258` from 1 | 259 | 3 | E1003 |
| `x: i8`, `x -= 200` from 127 | -73 | -73 | E1003 |
| `d: Dict<i64, u8>`, `d[1] = 257` | E1003 | E1003 | E1003 |

The decision named locals, elements and fields, not dictionaries. A dictionary value follows the array rule here because both seed lanes already refuse it; the self-hosted compiler accepted it before. A reviewer still has to confirm this.

The rule was run over the real sources before it landed. Of the 12,801 `.spl` files under `src/compiler` and `src/lib`, 3,146 have a plain or compound store whose right side holds an integer literal above 127 or a negative one, or whose right side continues on another line. 3,134 of those, and 50 of the other 9,655 picked at random, were lowered to HIR with the check on: no rejection. Three deliberate errors in a canary file were reported in each sweep. The remaining 12 did not lower in the sweep harness. Those 12 and the 1,142 files with a module, name or type the harness could not resolve hold 975 stores of a bare literal of that size, the only form the rule can refuse; each was compared with the declaration of its target, and all fit.

`xs.push(256)` on a `[u8]` was still accepted everywhere then: the seed interpreter stores 256, the JIT and the self-hosted interpreter 0. Refused since the repair of 2026-12-23 below.

## Where the lanes disagree (not claimed by the spec)

`n` is 300 unless stated. LLVM is rc.78 `native-build`.

| program | seed interpreter | seed JIT | LLVM |
|---|---|---|---|
| `return n` from `-> u8`, and as a tail value | 44 | 300 | 44 |
| nested `fn f(a: u8)` called with `n` | 44 | 300 | 300 |
| module `val G: u8 = id(300)` | 44 | 44 | 300 |
| `u8(300.7)` | 44 | 255 | 44 |
| `i32(5000000000.0)` | 705032704 | 2147483647 | 2147483647 |
| `val o: u8? = n` | 300 | 44 | 300 |

The interpreter keeps the wide value for the nested function and the optional slot, as LLVM does. The optional slot has its own record: `llvm_optional_narrow_slot_keeps_wide_2026-12-22`.

## Cost

Two `i64` programs on the HIR interpreter, itself run by the seed (sha256 `471f3e4839dc`). CPU milliseconds of the best of 25 rounds per process, the order alternated. "Compiled" is the seed JIT, six processes each way; "as source" is the seed interpreter, ten each way.

| program | best before | best after | median before | median after |
|---|---|---|---|---|
| 900 pushes of values up to 899000, compiled | 141 | 138 | 147 | 144 |
| 900 rounds of two element stores, compiled | 200 | 194 | 229 | 228 |
| 900 pushes, as source | 1081 | 1075 | 1114 | 1116 |
| 900 rounds of two element stores, as source | 1059 | 1079 | 1088 | 1116 |

Compiled, neither is slower. As source, an assignment is about 2% slower: each one asks whether its target is narrow. A push looks up the declared type of its array only once the program has declared an array of a narrow integer; before that gate, a push of a value above 127 was 5% slower.

## Verified

On the seed `471f3e4839dc` running `src/compiler`: `interpreter_narrow_cast_store_spec` (9 examples), `interpreter_narrow_int_range_spec` (11) and `narrow_integer_slot_validation_spec` (16, three of them changed from the old rule). `hir_execir_hotpath_regression_spec` still compiles the interpreter with the JIT, which an untyped tuple binding had broken for a while.

## Not verified

No self-hosted binary was built from the fix.

## Review 2026-12-23

51 run-time stores and 62 literals were compared on the self-hosted interpreter, both seed lanes and rc.78 native.

These places still keep the wide value (300 stays 300, rc.78 native gives 44): `xs.insert`, `xs.extend`, a `map` result
bound to `[u8]`, a tuple slot `(u8, i64)`, destructuring a `(u8, u8)` result, a tuple return, and an enum payload `E.A(u8)`.
All other run-time stores agree with rc.78 native.

These literals are still accepted: `xs.insert(0, 256)` and `val t: (u8, i64) = (256, 1)`. `N(f: 256)` and a default
`a: u8 = 256` are refused only when the interpreter runs them, not at lowering. Whether native refuses them is not checked.

The dictionary rule is confirmed: `d[1] = 257` and `d[1] += 258` on a `Dict<i64, u8>` are E1003.

## Repair of the residual, 2026-12-23

- The seven places above narrow now, as do an array element of an array literal, a named or generic enum payload, and
  a push onto a field. The expected values are those of an indexed read in rc.78 native code.
  Native itself keeps the wide value in most containers, a tuple slot included
  (`llvm_nested_array_literal_keeps_wide_elements_2026-12-23`).
- HIR lowering, so every lane, refuses a literal that does not fit in `push`, `append`, `insert`, `extend`, a tuple slot,
  an enum payload and a parameter default. rc.78 native accepted `insert`, `push`, tuple and enum payload literals and
  stored 0, and accepted the parameter default.
- Native already refuses `N(f: 256)` and a field default `f: u8 = 256` in MIR lowering, so those checks stay where they are.
- Not refused: a literal in the payload of a generic enum (`G.V("a", 256)`).
- An optional slot keeps the wide value, as native does.
- Not narrowed: `xs.push([n])` on a variable declared `[[u8]]`.
- Not narrowed: an `f32` array. `xs.push(0.1 + 0.2)` on `[f32]` reads back 0.300000000 on the interpreter and
  0.300000011 in native code. The rows here speak of integers only.

## Not covered: a field of a generic struct whose type argument is narrow (2026-12-23, rel100-value-gaps4-c21f)

```simple
struct Box<T>:
    v: T

fn u8f(a: u8) -> i64:
    var c = Box(v: a)
    c.v = c.v + a
    c.v as i64          # u8f(200u8): HIR interpreter 400, native 144
```

The field is declared `T`, so the store sees no narrow type and keeps the wide sum. Native code is right since the generic struct field holds a tagged word and the read decodes at the bound type (`native_generic_struct_getter_int_field_zero_2026-12-23`). Seen as answer 21 of the review fixture `fx/a.spl` (200400 interpreted, 200144 native). Not fixed in this lane: the narrow stores of the interpreter belong to the lane of this record.
