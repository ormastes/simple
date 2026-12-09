# Cranelift / JIT: `ts.get(t.len() - 2)` inline reads the wrong element

Status: OPEN, P1 (db row `BUG-CRANELIFT-INLINE-TEXT-LEN-ARRAY-GET-RAW-INDEX-20261209`).
Found 2026-12-09 while fixing
`seed_native_text_array_get_index1_none_2026-12-09.md`. Not fixed on that
branch; a separate lane owns it.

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

## Diagnosis (likely, not confirmed)

This is the raw-index-into-`rt_get` signature, not double boxing. A raw 8
decodes as element 1, and raw 1 or 3 fail the INT-tag test and return None.
Double boxing would give None for 8.

Cranelift's `box_dict_key` boxes the `rt_get` index only when `key_is_int`
(`codegen/instr/closures_structs.rs`). The inline text `len()` result
(`t.len() - 2`, with `t` text) is apparently not typed int in Cranelift's vreg
map, so the raw word reaches `rt_get`. Through a local, the index is typed
int. `.at` and `ts.len()` take paths that are right.

## Likely fix

Route Cranelift's statically-Array `get` (`("Array", "get")` in
`codegen/instr/methods.rs` and the name tables) to the raw-index `rt_at`, as
the LLVM fix did (`llvm_get_owner_is_array`). `rt_at` is the same operation
as `.at(i)`, so no boxing and no type-map lookup are needed. Check the
interpreter / JIT script-entry path separately, because the `run` lane shows
the same answer.
