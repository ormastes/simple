# DSL / frontend / backend-plugin plan — M0/M8 items not doable on the Windows host

**Date:** 2026-12-03
**Plan:** `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md`
**State:** `.spipe/dsl-frontend-backend-plugin/state.md`
**Status:** open — blocked on host (no deployed pure-Simple full CLI, no Linux/WSL on the Windows dev host)

M1–M7 are complete. These M0/M8 acceptance items need evidence that cannot be produced
on the Windows host. Do not tick AC-6, 7-verify or 8-ship until each row has evidence.

| # | Item | Needs | Evidence bar |
|---|------|-------|--------------|
| 1 | Runtime load-trace of `cli/main` (which modules/plugins load per command) | deployed pure-Simple full CLI, Linux strace | todo 873: `sh scripts/check/check-cli-load-trace.shs --binary <full-cli> --out doc/10_metrics/perf/cli_load_trace_<date>.sdn` -> PASS + committed receipt |
| 2 | Cold / warm / incremental startup and max-RSS vs the M0 baseline | deployed full CLI on a quiet Linux host | todo 874: `sh scripts/check/check-entry-startup-baseline.shs` (`--record --reason` once to seed `config/perf/entry_startup_baselines.sdn`); closure counts stay in `check-entry-closure-ratchet.shs` |
| 3 | Link maps of the slim CLI (which objects/sections survive) | native link of the full CLI (`-Wl,-Map`, `--print-gc-sections`) | todo 875: `sh scripts/check/check-slim-cli-link-map.shs --map <map> --gc-log <log> --out-dir <dir>` -> PASS + TSVs for `produce-native-link-attribution.shs` (#13744) |
| 4 | Real backend provider (LLVM/Cranelift plugin, not the fixture) `describe` + `run` on Linux | Linux host with clang, a built provider and the full CLI | todo 876: `sh scripts/check/check-real-backend-provider-linux.shs --provider <so> --simple <full-cli> --expect-*`; fixture-level bridge already runs on ubuntu/macOS CI (#13873, `backend-plugin-bridge.yml`) |
| 5 | CUDA plugin produced-export check | CUDA-capable Linux host | todo 877: `sh scripts/check/check-backend-plugin-produced-exports.shs --manifest config/build/backends_cuda.sdn` (`nm -D` of the produced plugin vs the manifest entry's `@export("C")` set + every non-static `simple_*` function of the C shim, e.g. `simple_backend_plugin_v1`, `simple_portable_source_reserve_v1`) |

## Already done (not part of this todo)

- Fixture-level describe/run on Linux + macOS CI: #13873.
- Static closure ratchet for `default_composition.spl` (<= 26 files): #13907.
- `cli/main.spl` / `bootstrap_main.spl` static ratchet: in progress (closure walk too slow under the seed).

## Resume

Once a full CLI is deployed (or a Linux/WSL host is available): run rows 1–3 on it, record
receipts, then rows 4–5 on Linux, then tick AC-6 / 7-verify / 8-ship in the state file.

## Acceptance scripts (2026-12-03)

Each script is fail-closed (`PASS` / `FAIL` / `ERROR — nothing was checked`; a missing host
prerequisite is ERROR) and has a `--selftest` that runs on the Windows dev host with fixtures or
stubs. The selftest proves the gate's wiring; it is NOT the host evidence the rows above require.
Rows 873-877 in `todo_db.sdn` carry the exact command, host and evidence bar.
