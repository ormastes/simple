# convnodes: nil payload in convert_flat_pattern; Result tuple slots u64/[u8]

**Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)

Run-27e Phase 3 failures (no object for the modules below).

1. `compiler.frontend._FlatAstBridge.convert_nodes` (convert_nodes.spl:1672):
   `PatternKind.Array(arr_pat_elems, nil)` -> MIR "nil outside unsafe into optional
   payload slot (declared 'text?'); use None". Fixed: `None`. Permanent source fix.
2. `lib.nogc_sync_mut.io.retained_file`: `_retained_metadata -> Result<(u64, [u8]), text>`
   -> MIR "unsupported Result tuple payload element type" (slot 0 u64, then slot 1 array).
   `result_try_tuple_field_type` (50.mir/_MirLoweringExpr/result_tuple_payload.spl)
   admits only i64/bool/f64/text/tuple/record/unsized-array of admitted elements.
   Same class as resopt_result_optional_tuple_unwrap_2026-10-25.md.
   Workaround (@workaround in source): return a `RetainedMeta` record instead of a tuple.
   Open compiler bug: admit u64 (and u8 arrays) in Result tuple slots.

## Trap: decorator placement
`@unsafe(...)` attaches to the next item. Inserting a struct between the decorator
and `fn _retained_metadata` moved @unsafe onto the struct and left the fn without
it. Put new declarations ABOVE the decorator.

Also swept every `else: nil` into an `Expr?` slot and `defer_return_replay(nil, ...)`
in convert_nodes.spl to `None`.

## Native proof (2026-10-25, Stage 2 p2shard-17, aarch64 cranelift)
- Tiny entry importing `convert_flat_pattern`: native-build rc=0; object exports
  `convert_flat_pattern`, `defer_return_replay` (42 T symbols).
- Tiny entry running `retained_file_open` (missing path -> Err, quota 0 ->
  `SCVDB_FILE_QUOTA`, `/etc/hostname` -> size 11, identity 56 bytes) and
  `retained_file_identity_unchanged` -> `Ok(true)`: native-build rc=0, binary rc=0.
  This needed a second workaround, see
  `native_u8_array_ne_compares_reference_2026-10-25.md`.

## 2026-12-22 verification (linux_x86_64)

Closed. b05_b3.spl PASS resulttuple: Result<(u64, [u8]), text> builds and runs, exit 0; result_tuple_slot_metadata_spec.spl 4/4, result_tuple_unwrap_spec.spl 25/25 PASS. No @workaround naming this bug remains in src.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
