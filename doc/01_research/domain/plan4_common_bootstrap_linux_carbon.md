# Domain Research — Plan 4: Common Bootstrap on Linux (`release/1.0.0`)

**Date:** 2026-12-11 (KST)
**Scope:** Self-hosting compiler bootstrap scheduling, producer-matched artifact caching, Linux cgroup v2 memory budgeting, and cohort bisection for compiler/library/runtime backlogs.

---

## 1. Staged Self-Hosting Bootstrap & Producer Provenance (DDC Principle)

In multi-stage self-hosting compilers (`Phase 1 Rust seed -> Phase 2 trusted compiler -> Phase 3 debug/spy -> Phase 4 release CLI -> Phase 5 essentials -> Phase 6/7 backend & internal-linker validation`), a binary's behavior depends on the **triple** `(source_tree_digest, producer_binary_digest, target_triple_and_flags)`:
- **Immutable Producer Admission:** Any candidate compiler built in Phase `k` must pass an executable smoke check (compiling and executing `Hello` with verified stdout and exit code `0`) before it can act as the producer for Phase `k+1` or for parallel regression suites. Link success alone is vacuous when enum discriminants, ABI layouts, or runtime stubs are mismatched.
- **No Circular Seed Substitution:** Because the Rust bootstrap seed contains its own parser, HIR lowerer, and vendored runtime, measuring pure-Simple compiler parity (e.g., `@sffi` parsing, indented `if`-expression `else:`, Stage-3 memory retention, or `simple-debug` XRay spy emission) against the Rust seed produces false greens. Every Stage-2+ claim must be bound to an admitted pure-Simple producer digest (`require-self-hosted.shs`).
- **Single-Wave Phase-1 Crossover:** Changes to `src/compiler_rust/**` invalidate every downstream Phase-2/3/4 producer fingerprint. Batching seed-side fixes upfront in Wave 1/Phase 1 prevents repeated cold rebuilds of the 4,282-module compiler closure.

---

## 2. Content-Addressed Cache Lineage & Library-Unit Static Archiving

Compiling a ~4,300-module compiler and stdlib closure serially per bug/TODO is prohibitively expensive:
- **Pack-Level & Interface-Digest Separation:** Under Carbon's 16-pack DAG (`config/build/carbon_lib_packs.sdn`) and `lib-split` static library units (`StaticUnits` / `.lib.sdn` sidecars recording `sha256` + `iface_digest`), private-body repairs preserve the pack's `iface_digest` and trigger `RELINK_ONLY` rather than cascading recompilation across downstream packs.
- **Worktree Cold-Cache Trap Prevention:** An isolated `git worktree` starts with an empty `build/` directory unless pre-seeded or pointed at a producer-matched read-only/CoW object cache under `/tmp` or a dedicated build root. Reusing verified Stage-2/3/4 caches requires identical `(producer_sha256, backend, composition, env_policy_digest)` and strict single-writer directory locking (`<out>.lock/pid`).

---

## 3. Linux Cgroup v2 Memory-Bounded Scheduling

Measured Stage-2/3/4 compiler workers on Linux `x86_64` hold substantial anonymous RSS (`12 GiB` peak in MIR lowering for `compiler_cli_build` vs `18.5 GiB` in monolithic `compiler.snapshot`):
- **Preventing Memcg OOM Misdiagnosis (`exit=143`):** When a Linux `systemd-run --user --scope -p MemoryMax=18G|20G` cgroup runs out of memory, the kernel OOM-kills the worker (`SIGKILL`) and systemd's `DefaultOOMPolicy=stop` sends `SIGTERM` to the scope (`exit=143`), which naive harnesses misclassify as a hang/watchdog timeout. `tree-rss-policy.shs` enforces a minimum `MemoryMax >= 31 GiB` floor (`64G` recommended for parallel 2-worker Stage-2/4 builds).
- **Accurate Worker Pricing:** Over-estimating per-worker RSS (`30 GiB` HIR estimate inside a `31 GiB` tree budget vs `12 GiB` measured peak) serializes a 4,282-module closure into 1 worker (~17 h across 67 rounds), exceeding 4-hour CI timeouts (`TODO 881`). Pricing workers from measured RSS admits 2 parallel workers while remaining safely inside a `64 GiB` cgroup ceiling.

---

## 4. Batched Cohort Execution & Binary-Split Bisection

When 76 open tracker rows share a single bootstrap lineage:
1. **Minimum-Stage Grouping:** Route each row to its minimum required bootstrap phase (`P1..P7`) and resolve `TBD` tags upfront so rows needing only `T0/P1`, `P2`, or focused `src/lib` specs execute immediately without waiting for `P5/P7`.
2. **Parallel Independent Regressions:** Launch independent unit/integration/tool specs concurrently with long bootstrap phases using separate `--cache-dir` paths (`tmpfs` `/tmp` on low-root-disk hosts).
3. **Binary-Split Bisection on Cohort Regression:** When a batched cohort introduces a stage regression, bisect the batch in `O(log N)` builds (`N <= 8` per wave) rather than running `O(N)` full bootstrap cycles, preserving the hard 6-cycle repair cap.
