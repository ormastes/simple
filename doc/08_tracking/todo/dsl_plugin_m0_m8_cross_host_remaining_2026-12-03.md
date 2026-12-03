# DSL / frontend / backend-plugin plan — M0/M8 items not doable on the Windows host

**Date:** 2026-12-03
**Plan:** `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md`
**State:** `.spipe/dsl-frontend-backend-plugin/state.md`
**Status:** open — blocked on host (no deployed pure-Simple full CLI, no Linux/WSL on the Windows dev host)

M1–M7 are complete. These M0/M8 acceptance items need evidence that cannot be produced
on the Windows host. Do not tick AC-6, 7-verify or 8-ship until each row has evidence.

| # | Item | Needs | Evidence bar |
|---|------|-------|--------------|
| 1 | Runtime load-trace of `cli/main` (which modules/plugins load per command) | deployed pure-Simple full CLI | trace receipt per entry, committed under `doc/10_metrics/perf/` |
| 2 | Cold / warm / incremental startup and max-RSS vs the M0 baseline | deployed full CLI on a quiet host | `scripts/check/check-entry-closure-ratchet.shs` (strace, Linux) rows for the slim entries |
| 3 | Link maps of the slim CLI (which objects/sections survive) | native link of the full CLI | `-Map` output + section_gc attribution (#13744 machinery) |
| 4 | Real backend provider (LLVM/Cranelift plugin, not the fixture) `describe` + `run` on Linux | Linux host with a built provider | transcript; the fixture-level bridge already runs on ubuntu/macOS CI (#13873, `backend-plugin-bridge.yml`) |
| 5 | CUDA plugin produced-export check | CUDA-capable Linux host | `nm` of the produced plugin vs `backends_cuda.sdn` |

## Already done on Windows (not part of this todo)

- Fixture-level describe/run on Linux + macOS CI: #13873.
- Static closure ratchet for `default_composition.spl` (<= 26 files): #13907.
- `cli/main.spl` / `bootstrap_main.spl` static ratchet: in progress (closure walk too slow under the seed).

## Resume

Once a full CLI is deployed (or a Linux/WSL host is available): run rows 1–3 on it, record
receipts, then rows 4–5 on Linux, then tick AC-6 / 7-verify / 8-ship in the state file.
