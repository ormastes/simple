# Simple JIT, Loader and Shared Linker Optimization — TLDR

The [complete plan](simple_jit_loader_shared_linker_optimization_2026-12-01.md)
preserves the supplied review and adds Astra's release-branch assessment.

- First establish strict actual-executor receipts, correct recursion,
  compiler-owned analysis admission and executable-generation lifetime.
- Keep Interpreted/Fast/Optimized semantic tiers independent of providers.
  MIR owns semantic rewrites; shared policy consumes advisory observations.
- Reuse the existing Simple linker engines and common contracts. The loader
  owns publication, exact mappings, metadata and safe retirement.
- Keep cache hits compiler-free. Keys include semantic, dependency, ABI,
  provider, optimizer, runtime and CPU identities; invalidate affected closures.
- Hot calls use numeric observations and typed handles, without source scans,
  clocks or filesystem operations. Bound compilation, profiles and retired code.
- Qualify CPU/OS/ABI tuples through separate emit/link/execute/tier/performance
  evidence. A target name, object or emulated result does not prove native speed.
- The historical RC72 comparison used interpreter fallback and crashed on
  recursion; it establishes no native JIT/Bun performance ratio.

Two source candidates are prepared: validated ordered-table relocation lookup
and JIT variable-fact append reuse. They are not production/performance-qualified.
Run the real self-hosted specs and paired p95/RSS cohorts before accepting them.
See the [verification status](../../../09_report/compiler/jit_loader_optimization_2026-12-01.md).
