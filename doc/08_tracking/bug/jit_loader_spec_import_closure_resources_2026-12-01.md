# Focused JIT/loader specs pull a large compiler closure under RC71

Date: 2026-12-01. Status: observed diagnostic resource problem; no root cause established.

PR #13351 has two pure-helper owners and 14 authored regression scenarios.
Running each real spec through the calibrated official RC71 interpreter child
with exact compiler sources from `48a84495ce5`, the original matching RC71
library and no stubs admitted 549 files (loader) and 530 files (JIT).
Each diagnostic process exceeded 12 GiB resident memory during HIR lowering,
before any candidate assertion receipt. Startup also spent several minutes
materializing the admitted source snapshot. These are observations on a mixed
current-compiler/retained-library diagnostic composition, not a comparison with
a qualified baseline or evidence that this patch caused a regression.

The loader imports existing `SmfSymbol` and `SmfRelocEntry` implementation
owners; the JIT imports existing optimizer/MIR owners. Investigate the actual
transitive graph and interpreter retention before extracting canonical neutral
records or pure policy. Do not replace production types with test doubles,
copy algorithms into a fixture, or reduce the asserted body count to get PASS.
The final run outcomes live in the associated report.

Evidence: `build/jit-loader-evidence/rc71-candidate48-{loader,jit}-direct-child.*`
and `candidate48-resource-watch.sdn`. Supervisors cap each run at 900 seconds;
a later resource backstop caps an owned process at 16 GiB RSS or stops it if
host free memory falls below 8 GiB. The backstop was added after the growth
was observed, so it is not a preregistered performance budget. It never targets
another session's processes.

Acceptance for a future repair: run all 9 loader and 5 JIT named bodies using
real production APIs, retain green/red/empty calibration, report time and
peak/steady RSS for pinned baseline/candidate compositions, and retain full
compiler/core/MCP correctness gates. No speedup is inferred from source complexity.
