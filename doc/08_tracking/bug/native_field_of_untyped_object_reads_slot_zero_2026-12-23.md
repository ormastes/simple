# Native: a field of an object of unknown type reads slot 0

**Status:** CLOSED (P1) — fixed in PR #22038 (cc9f1b675851), closed 2026-12-29
**Date:** 2026-12-23

```
class Box:
    n: i64
    s: text
fn second(d: list) -> text:
    "{d[0].s}"
print second([Box(n: 7, s: "x")])      # native: 7, interpreter: x
```

The class of `d[0]` is not known when the code is lowered. Field access falls back to index 0 without a message, so every field but
the first is silently wrong. `val b: Box = d[0]` followed by `b.s` is right.

Wanted: a compile error that names the field and asks for a declared type. A wrong slot is never acceptable.

Measured again on 2026-12-24 on the merge of `work/rel100-list-any-land-c21f` with release 2f27e95dcbb: the same.

## Closure Summary (2026-12-29)

Fixed in PR `#22038` (`cc9f1b675851baec895a32d5a8f7fb07515d2114`, merge `704eeb48db46e8c347888c0f8d7330a4ba5e6fc4`), which promoted `W-FIELD-UNKNOWN-RECEIVER` to unconditional fatal `E-FIELD-UNKNOWN-RECEIVER` at `src/compiler/50.mir/_MirLowering/function_lowering.spl:3474`, removed it from `mir_lowering_advisory_ids()`, and fixed the 4 remaining sites in `mir_json.spl`, `codegen.spl`, `driver_pipeline_lowering.spl`, and `wasm_backend.spl`.

Verified at `SOURCE_SHA=b14d7982d0bea1170dd6ebc3bcf7d3aba69009ee` on `linux_aarch64` (`simple-seed` SHA-256 `92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`): `29/29 PASS` across all 5 specs (incl. 2 live LLVM AOT native executions in `unknown_receiver_field_spec.spl`). Cross-referenced Stage-4b `native-build` proof in PR `#22038`.

Evidence: [decision50_untyped_field_slot_zero_closure_2026-12-29.md](../evidence/decision50_untyped_field_slot_zero_closure_2026-12-29.md) (`doc/08_tracking/evidence/decision50_untyped_field_slot_zero_closure_2026-12-29.md`).
