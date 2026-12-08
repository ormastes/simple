# config/tools/ ownership

Canonical product inventory; release validation owns its schema. Entries declare
source and required qualification, not admitted artifacts or measured support.

| Entry | Owner |
|---|---|
| `FILE.md` | Layout ownership |
| `products.sdn` | `src/app/release/product_inventory.spl` |
| `error_report_tools.sdn` | `std.common.incident.error_report_policy_v1` (all 23 shipped tools `gh` error-report capability catalog, `default_way: not`) |
| `compute_policy_tools.sdn` | `std.common.compute.compute_policy_v1` (all 23 shipped tools SIMD/GPU compute policy catalog: `default_simd: true`, `default_gpu_offload: false`, first-select GPU opt-in) |

SPipe remains in its existing submodule lifecycle. T32 version input/tag belongs
to its release workflow. Payload closures and platform rows must come from exact
admission receipts; this inventory cannot turn a source entry into support.

Read-only consumer: `simple release products --root=.` (SDN by default;
`--json` is explicit interoperability output). Missing/invalid authority or
inventory returns nonzero. This command never signs, packs or publishes.
