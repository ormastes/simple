# JIT variable-fact append parity

Source: `test/01_unit/compiler/interpreter/tiered_jit_fact_append_spec.spl`.
Requirements: REQ-04, REQ-09, REQ-14. Manual authored from executable scenarios;
execution and docgen status are recorded in the verification report.

The shared JIT policy must preserve observations, fact order and admission when
variable facts append directly to the consuming list.

| Scenario | Expected behavior |
|---|---|
| Full, zero-count and empty variables | Exact five-fact order and conditional omission |
| Hot profile | Profile prefix followed by variable facts; independent prefix unchanged |
| Cold and absent analysis | Original rejection reason and exact fact sequence |
| Missing SSA evidence | Reject with original missing-transform reason |
| Backend consumers | Exact shared facts plus each backend's availability fact |

The source-pattern facts are unchanged legacy behavior. These tests do not
establish compiler-issued proof, backend execution or measured speed.

Focused inline interpreter evidence: all five named scenarios passed with
63 expectations. Assertions check exact lengths and each text position, avoiding
RC71 aggregate equality. This is a manually maintained companion; docgen and
canonical parent/native execution remain unqualified. See the verification
report and retained evidence SDN for the exact runtime and source identities.
