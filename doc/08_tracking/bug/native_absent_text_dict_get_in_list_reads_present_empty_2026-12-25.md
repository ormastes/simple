# Native: `[d.get("q"), "w"]` with a missing key holds a present ""

**Status:** FIXED (P1)
**Severity:** P1
**Found:** 2026-12-25

Element 0 of the list reads as a present empty text instead of an absent one; `d` is a dictionary of texts. No message, a wrong value. The interpreter is right.

```simple
fn j() -> text:
    val d: Dict<text, text> = {"a": "b"}
    val c = [d.get("q"), "w"]
    if val v = c[0]: return "present [{v}]"
    "absent"
fn main(): print j()
```

```text
native: present []
interpreter: absent
```

Measured 2026-12-25 on cc59b10c83a; in the review of 36dbf25f7f3 (review197-tip.md) the same on 0a26fa6a5e4.

## 2026-12-26 resolution (Lane C41, `76a52bc983`)

Fixed in pure-Simple MIR lowering:
- Taught `text_option_payload_v1` (`src/compiler/50.mir/_MirLoweringExpr/array_accessor_plain_v1.spl`) to consult `declared_container_read_type(expr)` (mirroring `scalar_option_payload_v1`) and widened `declared_container_read_type` (`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`) to resolve `get` receivers via `method_call_receiver_declared_type_v1` so `[d.get("q"), "w"]`, `["w", d.get("q")]`, and `[h.d.get("q"), "w"]` infer element slot `text?`.
- Added `box_decoded_text_option_v1` in `box_runtime_value` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`) so `decoded_text_option_locals` preserve `RT_NIL` (`3`) when `rt_is_none` is true and tag present text (including present empty `""`) via `rt_string_new`.

Evidence:
- Reproducer: `test/01_unit/compiler/50.mir/absent_text_dict_get_in_list_repro_spec.spl` (2/2 PASS: HIR interpreter + native LLVM)
- Prevention: `test/01_unit/compiler/50.mir/absent_text_dict_get_in_list_prevention_spec.spl` (3/3 PASS: MIR guard + HIR interpreter + native LLVM)
- Regressions: `test/01_unit/compiler/mir/option_number_places_native_spec.spl` (63/63 PASS)
