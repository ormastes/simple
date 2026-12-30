# Native: `xs.join(sep)` over elements that are not text gave only the separators

Status: FIXED (2026-12-27, Decision 39 steps a/b/c complete: E-JOIN-NON-TEXT fatal MIR lowering error for typed and literal non-text receivers + runtime panic for erased/dynamic non-text elements). Severity: P1.
Found in review 153 (case 8 of its probe); first seen by the author of the
reviewed change.

```
val a: [i64] = [10, 11, 12]
print(a.join(" "))
```

| lane | result |
|---|---|
| self-hosted interpreter | stops: "join needs text elements" |
| Rust seed | `10 11 12` (seed_join_formats_non_text_elements_2026-12-24) |
| native, before | two blanks, exit code 0; `[70000, 80000]` crashed |

`rt_array_join_any` reads a slot as a text handle or a char pointer. A tagged
integer below 8192 gave empty text; a larger one was read as an address. A
`[u8]`, `[u64]` or `[f64]` list and a literal receiver (`[1, 2].join(",")`)
were formatted.

## Rule (decision 39)

`join` is defined for `[text]` only.

- Step a: native stops with the interpreter's message, never formatted text.
  Done in the MIR lowering: every element is tested unless the element type is
  known to be text.
- Step b: the warning `W-JOIN-NON-TEXT` where the element type is known, with a
  count over src, lib, test and examples.
- Step c: the error `E-JOIN-NON-TEXT` when the tree is clean, with the hint
  `xs.map(\x: "{x}").join(sep)`.

Joins of numbers found in the tree and repaired with step a:
`src/lib/nogc_sync_mut/database/test_extended/database.spl` joined a `[f64]` in
two places (`last_10_runs` and the frozen cohort samples of a timing row).

native_integer_list_join_drops_elements_2026-12-23 describes the same defect and
asked for `3-4` as the result; decision 39 replaces that by the stop.
