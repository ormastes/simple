# native-build cold-init SCV admission takes ~386 s even for a hello entry

- **ID:** `native_build_cold_init_admission_wall_386s_2026-11-07`
Status: OPEN (P2) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)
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
