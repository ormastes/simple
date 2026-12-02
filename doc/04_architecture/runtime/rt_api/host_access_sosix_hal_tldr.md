# Simple host access through SoSIX and HAL — TLDR

- **Purpose:** Architecture, migration plan, and acceptance gates for enforcing that OS services route through **SoSIX** and device/hardware operations route through **HAL**, replacing broad path allowlists and prefix heuristics with reviewed canonical grants (`release/1.0.0`, 2026-12-02).
- **Core decision:**
  - **Ordinary Phase 3/4 compilation:** Always-on lightweight check over cached module roles, restricted imports, foreign declarations, and classified native references (`HOST-ACCESS-001..008`).
  - **Lint & LSP (`simple lint --host-access`):** Alias/re-export resolution, source-tag validation, raw-handle public API leak checks, shortest dependency paths, and safe equivalent-call fixes.
  - **Analytic build (`simple build --profile analytic`):** Cross-module reachability, startup pre/post-handoff transition verification, native object/image ABI inspection (ELF/PE/Mach-O/WASM), hostless closures, and Lean/TLA+ formal replay.
  - **Intentional access:** Versioned SDN policy (`config/policy/host_access_policy.sdn`) with stable grant IDs referenced by `@host_access("<id>")` or sidecars; child policies may narrow, never widen.
- **Startup, hot-path, cache, and RSS/latency:**
  - Trusted release binaries carry **zero** policy instructions, startup reads, or extra dynlibs.
  - Ordinary compiler budget: `<= 1%` median regression on clean and single-module incremental builds; lint/proof tooling stays outside the normal compiler link closure.
  - Analytic cache is keyed by source, dependency summaries, target/ABI, flags, policy hash, extractor, and toolchain; grant or callee summary changes invalidate affected consumers.
- **Open next:**
  - [host_access_sosix_hal.md](host_access_sosix_hal.md) — full architecture & gates
  - [api_access_policy.md](api_access_policy.md) & [rt_api_group_policy.md](rt_api_group_policy.md)
  - `config/policy/host_access_policy.sdn` & `src/compiler/00.common/host_access/policy.spl`
  - `src/compiler/35.semantics/lint/host_access/checker.spl` & `src/compiler/90.tools/verify/host_access/analytic.spl`
  - `src/verification/host_access/` (`HostAccessPolicy.lean`, `StartupHostAccess.tla`)
