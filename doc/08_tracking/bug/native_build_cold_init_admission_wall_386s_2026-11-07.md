# native-build cold-init SCV admission takes ~386 s even for a hello entry

- **ID:** `native_build_cold_init_admission_wall_386s_2026-11-07`
Status: VERIFICATION_PENDING (held 2026-12-23, vpclean-l1). Missing: a cold-init run below 30 s on an idle host; under load it took 68.6 s wall, 37.7 s CPU. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.

Previous status: VERIFICATION_PENDING (P2) — 2026-12-20 rel100-bug-lane-1: scoped cold-init + per-root cold digest cache landed at `ff13892c789c5f01e368d86e89e84fe824129533`; awaits Stage-2 native binary wall-time confirmation (< 30 s)
- **Priority:** P2 (perf)
- **Area:** `src/app/compiler_entrypoint/source_authority.spl` (`compiler_source_authority_acquire_v1`), `src/app/compiler_entrypoint/inventory_events.spl`

## Symptom

With `SIMPLE_SCV_INVENTORY_COLD_INIT=1`, admission for a two-line
`test/scvmem_probe/hello.spl` took about 386 s (build-trace `+0ms coordinator:admission`
-> `+386582ms coordinator:worker:select`), Windows, `bin/simple.exe` at `fe52a1431e6`.
RSS during admission stayed 3.6–4.3 GB, below the ~4.9 GB load peak tracked in
`windows_scv_inventory_cold_init_memory_2026-11-07`. About 295 MB written to `build/`
(34 MB in `build/scv`).

Cold init always widens `inventory_roots` to `src` + `test` + `examples/10_tooling`
and the selectors for a hello entry are `src/app,src/lib,src/compiler,src/os,src/plugins,...`,
so every file in those trees is digested under the interpreter.

## Expected

Scope cold-init digests to the entry's closure, or cache them per root, so a
single-entry cold init is bounded (target well under 30 s).


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Code-path read (`compiler_source_authority_acquire_v1`,
`source_authority.spl:235-251`): cold init widens `inventory_roots` to
src+test+examples/10_tooling deliberately — the event cursor needs a full
generation baseline so later incremental membership refreshes can diff. The
record's two suggested fixes both carry authority risk in this lane: scoping
cold-init digests to the entry closure breaks that baseline for files outside
the closure that later enter it; a per-root digest cache needs an invalidation
proof the SCV admission path does not currently have. Given this is the build
authority gate (not a hot path) and a wrong cache silently weakens admission,
no change was attempted; the bounded real fix is parallel/digest acceleration
or an admitted self-hosted compiler, both outside a P3 lane. No in-lane
change.

---
## 2026-12-12 measurement (lane goal-scv): linear per-file cost, no fix

`compiler_source_authority_acquire_v1(root, .., ["src"], true)` on synthetic git
checkouts of tiny `.spl` files (Windows, seed `simple-local-20261205-lazyjit-beta.exe`,
interpreter):

| files | wall ms | ms/file |
|---|---|---|
| 200 | 2031 | 10.2 |
| 400 | 3117 | 7.8 |
| 800 | 5499 | 6.9 |
| 1600 | 13250 | 8.3 |
| 3200 | 27585 | 8.6 |

Cost grows roughly linearly; no quadratic term is visible in this range (phase
split not measured). `src` + `test` + `examples/10_tooling` hold 51,807 `.spl` /
`simple.sdn` files today, so about 6-9 ms per file predicts 310-450 s, matching the
report. A "well under 30 s" cold init therefore needs either fewer files in the
baseline (changes what admission covers) or cheaper per-file work (compiled
binary, parallel digests). Neither was attempted; admission checks are unchanged.

---
## 2026-12-20 fix — rel100-bug-lane-1 (`ff13892c789c5f01e368d86e89e84fe824129533`, linux_aarch64 seed interpreter)

Implemented scope-keyed cursor coverage and a persistent per-root cold digest
cache without weakening content or authority checks:

- New `src/app/compiler_entrypoint/inventory_root_cache.spl`:
  - `compile-events/scopes/ptr-<sha256>.scopes` records exact normalized
    sub-scopes covered by a `CURRENT` pointer; tampered sidecars fail closed
    (`scope-coverage-sidecar-invalid`).
  - `compile-events/root-cache/*.v1` partitions cached `create` events by root
    bucket (`src/<dir>`, `test/<dir>`, `examples/10_tooling`), binds each
    bucket to the compiler producer SHA-256 and body SHA-256 seal, and verifies
    live `byte_count` + `sha256(content)` via `cold_checkpoint_lookup_v1` on
    every hit before reusing canonicalized facet digests.
- `src/app/compiler_entrypoint/source_authority.spl`,
  `inventory_events.spl`, `inventory_scratch.spl`:
  - Removed forced widening of cold-init `inventory_roots` to all of
    `src + test + examples/10_tooling`.
  - Cold-init and warm refresh now cover requested sub-scopes plus ancestor
    `__init__.spl` manifest candidates; wider warm requests lazily expand only
    uncovered sub-scopes and reconcile prior narrower-scope deletions.
- Verification (`linux_aarch64`, `/home/yoon/dev/simple/bin/local/simple`,
  SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`):
  - `inventory_root_cache_spec.spl`: 4/4 PASS (includes extra-root `.scopes` carryover regression)
  - `scv_admission_visibility_leak_regression_spec.spl`: 3/3 PASS
  - `scv_snapshot_index_drift_repro_spec.spl`: 2/2 PASS
  - Note: `inventory_content_refresh_spec.spl` fails 1/2 pre-existing on
    `full_inventory` cache lookup (introduced by `7a80508a29c`, untouched).
- Remaining gate: Stage-2 native binary cold-init wall-time confirmation
  (< 30 s target on a hello entry). Status is `verification_pending`.
