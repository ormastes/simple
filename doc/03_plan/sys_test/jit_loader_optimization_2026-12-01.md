# Finite verification inventory

The full program's system matrix remains in sections 18–19 of the architecture.
This slice changes pure helpers; focused unit SPipe directly exercises the
production APIs, without replacing future native CLI or replacement system tests.

| Requirement | Spec | Coverage |
|---|---|---|
| REQ-05, REQ-14 | `test/01_unit/compiler/loader/smf_reloc_lookup_order_spec.spl` | Ordered search, unsorted/mixed fallback, full/partial overlap, gaps, widths, i64 boundaries, input/error order |
| REQ-04, REQ-09, REQ-14 | `test/01_unit/compiler/interpreter/tiered_jit_fact_append_spec.spl` | Exact fact order, empty/zero-count facts, hot/cold and absent-analysis rejection, backend facts |

Run each new spec and existing relocation/hotspot specs once with the self-hosted
runner. Run optimizer guidance on both owners. Collect all independently runnable
compiler/lib/MCP/LSP and interpreter integration gates; unavailable commands stay
blocked. Run both direct-env guards, verify zero executable specs in `doc/06_spec`,
and review the exact PR diff. No Rust seed substitution or zero-test PASS.

Compare identical immutable producers and fixtures with raw samples, p50/p95,
peak/steady RSS and checksums. Bun/HotSpot claims require the full supplied
protocol. Retain passing evidence and stop at convergence; retry only changed
or newly diagnosed failures within six cycles.
