# Native: an optional value stored in a plain slot leaves the address of the option box there

**Status:** VERIFICATION PENDING. Repaired in source by `4b30fd53acb`, and the last case, an optional pushed into a `list` and read with `get`, by PR #20325 (`03cbe100340`). Waits for a Stage 2 with that merge.

- **Found:** 2026-12-23, beside `untyped_var_collection_binding_loses_identity_2026-10-10`
- **Component:** `src/compiler/50.mir/mir_lowering_stmts.spl`, field assignment (line 3447)
- **Fixture:** `test/fixtures/repro/vpclean_l9/native_optional_in_plain_slot.spl`; controls `test/fixtures/repro/vpclean_l9/native_optional_in_plain_slot_controls.spl`

```simple
struct P:
    x: i64

fn main():
    val b: [i64] = [7, 8]
    var p = P(x: 0)
    p.x = b.get(0)
    print "x={p.x}"     # x=187650723392321, exit code 0
```

`get` returns a `T?` (settled in `array_get_contract_drift_crypto_2026-10-18`). The program must be refused at compile time, or the value must be unwrapped. It must never read as an address.

## What was run

Admitted Stage 2, sha256 `12300caf1aed9aeed21b232843595e7bdff750f95257bca5766b48df645b4eb7`, source `eefba6a212f`: `compile <file> --format=native --backend=cranelift`, one small program for each line. Every program compiled without a diagnostic about the optional. All exit codes were 0 except for the absent values. Not rechecked with a compiler built from the release tip (`451f846d3df`).

`b` is `val b: [i64] = [7, 8]`; "address" is a number such as 187650723392321 that changes from run to run.

| Wrong | Result |
|---|---|
| `p.x = b.get(0)`, struct field; `b` declared `[i64]` or `list` | address |
| `p.x = opt(7)` and `p.x = o` for `o: i64?` | address |
| The same in a class field, from outside or as `self.x = b.get(0)` | address |
| `p.x + 1`, `p.x == 7` afterwards | address + 1, false |
| `val a: [i64] = [b.get(0), 1]`, then `a[0]` | address |
| `m["a"] = b.get(0)` for `Dict<text, i64>` | address |
| `xs.push(b.get(0))` or `xs.push(opt(7))` for `var xs: list`, then `val x: i64 = xs.get(0)` | address |
| `p.x = b.get(9)`, an absent value | address; no abort |
| `bool` field, value false | true |
| `f64` field, value 1.5 | a number near 0 |
| `text` field, value "hey" | empty |
| `u8` field, value 200 | address |
| `val x: text = l.get(0)` for `val l: list = ["hey", "you"]` | empty |

| Right | Result |
|---|---|
| `val x: i64 = b.get(0)`; `b` declared `[i64]`, declared `list`, or without a type, with literal or pushed numbers | 7 |
| `x = b.get(0)` for a declared local, an argument, a `return`, `1 + b.get(0)` | 7, and 8 for the sum |
| `P(x: b.get(0))`, `val x: i64 = opt(7)` | 7 |
| `var t: [i64]`, `t.push(b.get(0))`, `t.get(0)` | 7 |
| `xs.push(b.get(0))` for a `list`, then `xs[0]` | 7 |
| `a[0] = b.get(0)`, index store into `[i64]` or `list` | 7 |
| `p.x = m.get("a")` for `Dict<text, i64>` | 7 |
| `p.x = b.get(0).unwrap()`, `p.x = b.get(0) ?? 0` | 7 |
| `val x: T = b.get(0)` for `[bool]`, `[f64]`, `[i32]`, `[text]`, and for a `list` of bool, f64, i32, u8 | right |
| `val x: i64 = b.get(9)` | aborts: `.unwrap() called on None` |

So the shape first reported, `val x: i64 = buf.get(0)`, is right as long as the list holds plain numbers. It prints an address when a value was pushed into a `list` as an optional.

Not part of this row: `val x: u8 = b.get(0)` for `[u8]` gives 25 for 200. That is the byte element read, which has newer commits on release (`4f2e5fb83ae`).

## Where it comes from

Read in the source, not traced in a run. `option_payload_for_int_sink` and `option_scalar_payload_of` unwrap an optional at a declared local, an assignment to a local, a return, a constructor field and an argument. The arm for a field assignment (`src/compiler/50.mir/mir_lowering_stmts.spl:3447`) stores the value as it is. The array literal, dict value and `push` cases were not looked up. The rows `native_list_any_get_i64_sink_returns_option_handle_2026-11-07` and `native_option_int_sink_miss_and_payload_three_2026-11-07` (both closed) repaired the declared local and the return.

Type inference has a check for this, `E-OPTION-UNGUARDED-ASSIGN` (`src/compiler/30.types/type_infer/inference_control.spl`). Stage 2 `compile` reported nothing for these programs.

## Related

- `seed_optional_accepted_in_plain_scalar_slot_2026-12-23`: the seed. Its JIT prints an address for several of these programs as well, also for `val x: i64 = b.get(0)`; its interpreter prints 7.
- `optional_struct_stored_into_desugared_field_keeps_option_box_2026-10-25` (closed): the same fault for a struct value in one constructor.
