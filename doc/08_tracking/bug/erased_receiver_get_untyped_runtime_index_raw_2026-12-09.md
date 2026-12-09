# Erased-receiver `.get(i)`: an untyped runtime-call index reaches `rt_get` raw

Status: OPEN, P2 (db row `BUG-ERASED-RECEIVER-GET-UNTYPED-RUNTIME-INDEX-RAW-20261209`).
Found 2026-12-09 in review of `work/text-array-get-index-20261209`.

`.get(i)` on a receiver whose static type is erased still reaches the
receiver-dispatched `rt_get`. Erased receivers include text, a dict passed
untyped, and unknown types. `rt_get` reads a TAGGED index. Both backends box
the index only when their vreg type map says it is an int:

- LLVM: `llvm_rt_arg_is_tagged_value`.
- Cranelift: `box_dict_key` / `key_is_int`.

LLVM's `build_vreg_types` (`codegen/llvm/functions.rs`) leaves runtime-call
results such as `rt_array_len`, `rt_typed_words_i64_at` and text `len`
untyped. It types `BoxInt` dests as I64. So `<erased>.get(<runtime-call
result>)` passes a raw index: 8 reads element 1, and 1..7 answer None.

Typed arrays are not affected on LLVM, because `Array.get` routes to the
raw-index `rt_at`. The Cranelift variant of this class is
`cranelift_inline_text_len_array_get_raw_index_2026-12-09.md`.

Fix direction: port Cranelift's runtime-call result stamps (`instr/body.rs`)
into LLVM `build_vreg_types` and type `BoxInt` as ANY, as Cranelift does. First
audit every int-dependent consumer of the LLVM map: spill slot types,
compares, and the `rt_contains` needle gate. The same hazard already applies
to `rt_contains` needles.
