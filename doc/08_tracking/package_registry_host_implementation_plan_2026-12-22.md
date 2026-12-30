# Package registry row classification + host implementation plans

Date: 2026-12-22. Lane: pr-n. Base: `origin/release/1.0.0`.
Scope: package-registry acceptance cluster, todo ids 763–788, per
`doc/08_tracking/todo/package_registry_remaining_acceptance_2026-12-02.md`.

Each open row is classified by where its remaining *actionable* work can run:

- **HOST-IMPLEMENTABLE** — the remaining work is pure-Simple source in
  `src/lib/nogc_sync_mut/package` / `src/app/pkg` (plus `src/app/release`,
  `src/lib/nogc_sync_mut/archive`) that a lane can write and verify host-side
  with file-level `bin/simple check`, the `scripts/check` shell gates, and
  independent Python fixture oracles. Executable SSpec acceptance may still
  await an admitted FullCLI, but the source slice itself is not gated on one.
- **PRODUCER-GATED** — the row's acceptance evidence requires an admitted
  Stage-4 FullCLI, a qualified Linux/Windows/macOS producer or native host, or
  a provisioned hosted HTTPS registry origin. No amount of local source work
  advances the row.

Closed rows in the cluster (764, 768, 769, 780, 783) are excluded — the
mandate covers open rows only.

## Classification table (21 open rows)

| Todo | Key | Class | Basis |
|------|-----|-------|-------|
| 763 | mi-fullcli | PRODUCER-GATED | Requires obtaining/qualifying a source-matched admitted Stage-4 FullCLI pointer; absent on all current hosts. |
| 765 | mi-context | PRODUCER-GATED | Needs admitted FullCLI `simple check` on compiler/lib/MCP/LSP plus native MCP/LSP smoke. |
| 766 | mi-native | PRODUCER-GATED | Native mcpgdb bundle rebuild and live native MI lifecycle on admitted Stage-4 CLI. |
| 767 | coff-spec | PRODUCER-GATED | COFF weak-fallback spec passes 48/48 on seeds; acceptance is re-execution on admitted Stage-4 FullCLI. |
| 770 | linux-compiler | PRODUCER-GATED | Producing a qualified Linux LLVM Stage-4 FullCLI is producer/host work. |
| 771 | linux-update | PRODUCER-GATED | Git recovery SSpec passes 5/5 on seed; final qualification needs admitted Linux Stage-4 FullCLI (also `mkdirat` extern support for 772's path). |
| 772 | linux-publication | PRODUCER-GATED | Local publication spec needs admitted Linux FullCLI with `mkdirat` runtime support. |
| 773 | manual-standard | PRODUCER-GATED | Seven manual scenarios need native Stage-4 CLI with pkg subcommand. |
| 774 | manual-offline | PRODUCER-GATED | Signed offline manual needs off-host Windows AOT FullCLI + pinned fixture env. |
| 775 | hosted-origin | PRODUCER-GATED | Requires operator-approved HTTPS origin, role keys, serving-root mapping. |
| 776 | hosted-writer | PRODUCER-GATED | Live pre-CAS activation readback needs approved origin + admitted Linux FullCLI. |
| 777 | hosted-pointer | PRODUCER-GATED | Live post-CAS pointer verification needs approved origin + admitted Linux FullCLI. |
| 778 | hosted-admission | PRODUCER-GATED | Live GitHub OAuth registration and signed policy chain need external credentials and approved hosted TLS origin. |
| 779 | hosted-live | PRODUCER-GATED | Live publication/install over TLS on approved origin; Windows AOT FullCLI required. |
| 781 | release-acquisition | HOST-IMPLEMENTABLE | Remaining: scoped authenticated bounded JSON GET transport with provider credential authority, redirect handling, private spool ownership. Pure source in `src/app/release`. Live credential run stays producer-gated, but the transport slice is host-writable. |
| 782 | release-extraction | HOST-IMPLEMENTABLE | Remaining: ZIP64 (>4 GiB) envelope profile, complete staging inventory, refined rollback. Source in `src/lib/nogc_sync_mut/archive`, `src/lib/nogc_sync_mut/package/safe_extract.spl`. |
| 784 | resolver | HOST-IMPLEMENTABLE | Remaining: fix seed None/nil match bug at `resolver.spl:226`, SemVer solver-preference/constraint completeness, deterministic-response qualification. All pure source; see Plan A. |
| 785 | durable-store | HOST-IMPLEMENTABLE | Remaining: seed extern binding reconciliation for atomic writes, cooperating-writer concurrency soak, recovery orchestration. Pure source + harnesses; see Plan B. |
| 786 | streaming | HOST-IMPLEMENTABLE | Remaining: additional codecs, global PAX headers (`g`), pooled/resumable transport — all pure source in `src/lib/nogc_sync_mut/package/stream_archive.spl`, `src/lib/common/archive`. |
| 787 | platforms | PRODUCER-GATED | Cross-OS native execution matrix (Windows/macOS relocation, dynamic loader) requires admitted binaries on other-OS hosts. |
| 788 | performance | PRODUCER-GATED | Actual native workload timing, stage counters, RSS/network decode counters need admitted native binary; measurement harness itself is seeded but the row's acceptance is native. |

**Counts: 5 HOST-IMPLEMENTABLE (781, 782, 784, 785, 786), 16 PRODUCER-GATED.**

## Plan A — todo 784: transitive registry constraint and graph-lock correctness

Headline: close the seed-blocking `None`/`nil` match defect in `_ordered_candidates`,
harden SemVer constraint edges, and prove deterministic lockability replay — all
host-side pure-Simple source work.

**Effort: M** (single-lane, ~2–4 focused days).

### Target files

- `src/lib/nogc_sync_mut/package/resolver.spl` (674 lines) — owns
  `resolve_dependency_graph`, `resolve_frozen_lockfile`, `_detect_cycle_in_selected`
  (3-color DFS), `_ordered_candidates`. **The active defect:**
  `resolver.spl:226-232` matches `preferred_lock: Lockfile?` with
  `Some(lock)` / `nil:` arms, but the same file's `Option` idiom elsewhere
  (`:197-199`) uses `is_some()` / bare `None`. This is the
  STAGE2-97F762A Ex5/6 "None vs nil" interpreter failure: rewrite the match
  as an `is_some()`/nested-if chain (or align the whole file on one Option
  idiom) so seed T0/SSpec examples Ex5/6 pass.
- `src/lib/nogc_sync_mut/package/semver.spl` (370 lines) — SemVer 2.0.0
  parsing, prerelease identifier ordering, `0.x`/`0.0.x` caret bounds landed;
  extend with the remaining acceptance edge cases: constraint-conflict
  diagnostics that report *all* conflicting edges (not just first), prerelease
  channel handling under `allow_prerelease`.
- `src/lib/nogc_sync_mut/package/lockfile.spl` (457 lines) —
  `validate_lockfile_detailed` (64-hex SHA-256, pinned `@version` edges,
  cycle detection); add deterministic serialization order verification.
- `src/app/pkg/registry_graph_resolver.spl` (461 lines) —
  `RegistryUpdatePreferenceScope` (`Exact`/`Patch`/`Minor`/`Latest`),
  `filter_registry_preferences_for_update`,
  `solve_registry_package_graph_with_scope`.
- `src/app/pkg/registry_graph_plan.spl`, `src/app/pkg/registry_install_cli.spl` —
  `--update-package` / `--update-scope` wiring (already landed; extend only if
  Plan A changes the preference I/O contract).

### Existing partial implementations to extend

Deterministic transitive graph resolver with diamond backtracking, bounded step
budget, and refusal of un-lockable descriptors (wave 8, `resolver_graph_spec`
4/4); update-preference scopes + CLI wiring (wave 7, `registry_graph_resolver_spec`
36/36); exact prior-lock preference I/O (wave 5). What is missing is the
defect fix above plus the acceptance row's full matrix: conflict, cycles,
prerelease, frozen replay, deterministic resolution, and never admitting an
un-lockable descriptor.

### Work items

1. Fix `resolver.spl:226` None/nil match; verify file idiom consistency across
   all `Option` matches in `resolver.spl` / `semver.spl` / `lockfile.spl`.
2. Deterministic tie-breaking: when multiple releases satisfy a constraint,
   order by (version desc, digest asc) and prove stable output across replays.
3. Constraint-conflict diagnostics: collect and report every violated edge.
4. Extend `registry_graph_resolver_spec.spl` with the acceptance matrix cases
   (conflict / cycle / prerelease / frozen replay / un-lockable refusal).

### Test strategy (host-runnable harnesses)

- SSpec (when admitted runtime available per policy):
  `test/01_unit/lib/nogc_sync_mut/package/resolver_graph_spec.spl`,
  `test/01_unit/app/pkg/registry_graph_resolver_spec.spl`,
  `test/01_unit/app/pkg/lock_replay_spec.spl`,
  `test/01_unit/app/pkg/requires_range_spec.spl`,
  `offline_frozen_diamond_drill_spec.spl` — all with
  `--mode=interpreter --assert-ran`.
- Host-side gates runnable on any lane host:
  - file-level `bin/simple check src/lib/nogc_sync_mut/package/resolver.spl
    src/lib/nogc_sync_mut/package/semver.spl
    src/lib/nogc_sync_mut/package/lockfile.spl` (note: may fail on newest
    stdlib on a stale binary — record and proceed by read-review per lane
    policy),
  - `sh scripts/check/check-seed-extern-registry.shs` (no new externs allowed
    in this slice),
  - `sh scripts/check/check-seed-new-stdlib-function-dispatch.shs`,
  - independent Python SemVer/fixture oracle following the wave-6..8 pattern
    (generate graph fixtures, compute expected resolution externally, diff
    against spec fixtures).
- Regression anchor: the Ex5/6 examples from STAGE2-97F762A must pass after
  the idiom fix.

## Plan B — todo 785: crash-consistent durable package store and concurrent writers

Headline: reconcile atomic-write extern bindings with the admitted runtime,
and build the cooperating-writer crash/recovery soak that the single-process
specs cannot cover.

**Effort: M** (~2–4 focused days; the multi-process soak is the long pole).

### Target files

- `src/lib/nogc_sync_mut/package/store.spl` (663 lines) — owns
  `init_store`, `commit_generation` (two-phase journaled commits),
  `recover_journal` (pre/post-swap crash recovery), `acquire_lease` /
  `release_lease`, `gc_unreferenced_generations` (fail-closed, lease-aware),
  `rollback_generation`, `read_active_pointer`. Currently imports
  `file_atomic_write` from `std.nogc_sync_mut.io.file_ops`; the app-level
  CAS owner instead uses `file_atomic_write_bytes_durable`. **The active
  defect:** STAGE2-97F762A "unbound `rt_file_atomic_write`" — confirm which
  extern the store path binds on the admitted runtime, and route both call
  sites through the durable owner (or prove binding via the extern-registry
  gate) so store commits are atomic on every admitted target.
- `src/app/pkg/archive_active_state.spl` (337 lines) —
  `acquire_package_preparation_lease_v1`, `renew_package_preparation_lease_v1`,
  `release_package_preparation_lease_v1`, `gc_unreferenced_package_generations_v1`
  (preserves active, rollback, and actively leased generations).
- `src/app/pkg/registry_graph_activation.spl` (528 lines) —
  `gc_unreferenced_registry_graph_generations_v1` (verified active + rollback
  graph roots + active/corrupt leases under `.activation.lock`).
- `src/lib/nogc_sync_mut/package/safe_extract.spl` — shared
  `ExtractionLimits` / path validators (reuse, do not fork).

### Existing partial implementations to extend

Wave 8 landed the full journaled store (durable_store_spec 4/4 → 6/6);
waves 6–7 added lease renew and graph-generation GC (archive_active_state_spec
6/6, registry_generation_slot_spec 3/3, add_transaction_spec 7/7,
git_update_transaction_spec 5/5). What is missing: extern-binding
reconciliation (the STAGE2-97F762A failure), multi-process cooperating-writer
evidence, and concurrent recovery orchestration.

### Work items

1. Audit every atomic-write call site in the store path; bind to the durable
   owner; close the seed unbound-extern failure.
2. Cooperating-writer harness: N writer processes contending on the store
   lock + leases; assert exactly-one-committer and no torn generations.
3. Crash injection: kill a writer mid-journal (pre-commit and post-commit),
   restart, assert `recover_journal` reaches the documented
   `FinalizedForward` / `RolledBack` outcomes with byte-exact committed state.
4. GC soak: unreferenced generation GC under concurrent lease acquisition;
   verify active/rollback/leased generations are never reclaimed and cache GC
   cannot reap durable generations.

### Test strategy (host-runnable harnesses)

- SSpec (per policy on admitted runtime):
  `test/01_unit/lib/nogc_sync_mut/package/durable_store_spec.spl`,
  `test/01_unit/app/pkg/archive_active_state_spec.spl`,
  `test/01_unit/app/pkg/registry_generation_slot_spec.spl`,
  `test/01_unit/app/pkg/add_transaction_spec.spl`,
  `test/01_unit/app/pkg/git_update_transaction_spec.spl` — all `--assert-ran`.
- New IT spec: `test/02_integration/lib/nogc_sync_mut/package/durable_store_concurrent_writers_it_spec.spl`
  (multi-process soak; mirrors the existing
  `pkg_durable_store_concurrency_it_spec` 2/2 seed result at integration depth).
- Host-side gates runnable on any lane host:
  - `sh scripts/check/check-store-open-acid.shs` (existing store A/C/I/D gate),
  - `sh scripts/check/check-seed-extern-registry.shs` and
    `sh scripts/check/check-interpreter-extern-registry-gap.shs` (extern
    binding reconciliation),
  - file-level `bin/simple check` on touched files (same stale-stdlib caveat
    as Plan A),
  - independent Python journaling oracle: build fixture generations, corrupt
    or truncate journals at recorded offsets, replay recovery externally and
    diff byte identities.
- Regression anchor: STAGE2-97F762A unbound-extern failure must be gone;
    durable generations must survive cache GC.

## Notes for implementation lanes

- Both plans are source-only slices; the rows' full acceptance still requires
  admitted FullCLI re-execution — that stays PRODUCER-GATED per-row and does
  not block landing the source work.
- Do not substitute the Rust seed or unadmitted tools for qualification;
  seed/SSpec evidence is implementation evidence only.
