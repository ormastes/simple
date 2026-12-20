# Tiny GUI focus receipt — manual scenario companion

Executable specification: `test/01_unit/lib/tiny/gui_focus_receipt_spec.spl`.
Requirement: REQ-LIB-TINY_GUI_EVENT_DISPATCH-001.

| Scenario | Expected |
|---|---|
| Establish button focus using Tab | Success, changed, index 0 |
| Click separate text input | Success, action 0, target and focus 1, changed |
| Enter A | Success, changed, stored text A |
| Click same input | Success, unchanged, focus and text preserved |
| Click outside | Error, unchanged, focus and text preserved |
| Tab twice with one input | First changed; second successful but unchanged |

This is a manual companion, not generated SSpec output. The bounded historical
native component control passed the corresponding focus and text checks;
integrated SSpec and actual GUI presentation remain unmeasured.
