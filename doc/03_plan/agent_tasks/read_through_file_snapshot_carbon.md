# Agent Tasks — Zero-Overhead Read-Through On-Demand File Snapshot

**Date:** 2026-12-08
**Base Branch:** `release/1.0.0`
**Carbon Plan:** [read_through_file_snapshot_carbon_plan_2026-12-08.md](../compiler/perf/read_through_file_snapshot_carbon_plan_2026-12-08.md)
**Architecture:** [read_through_file_snapshot.md](../../04_architecture/read_through_file_snapshot.md)
**Detail Design:** [read_through_file_snapshot.md](../../05_design/read_through_file_snapshot.md)

---

## 1. Coordination, Stop Guard & Sidecar Policy

- **Merge Owner & Final Reviewer:** Plane 2 owner on `work/read-through-snapshot-20261208` -> `release/1.0.0`.
- **Isolation Rule:** Executed exclusively in non-sparse worktree `C:\dev\wt-bp\read-through-snapshot`; zero edits to `C:\dev\simple` or sibling worktrees.
- **Stop Guard:** Max **6** verify/fix cycles; each retry changes implementation or adds new evidence.
- **Lower-Model Sidecar Policy:** `N/A` across all lanes (`RTS-W1` through `RTS-W4`) — SCV security invariants (`NOFOLLOW`, fail-closed UTF-8, mid-run isolation, negative lookup pinning), native compilation compatibility, and Carbon/closure checks require single-owner high-capability execution.

---

## 2. Disjoint Execution Lanes (`RTS-W1` – `RTS-W4`)

| Lane ID | Scope | Exclusive Owned Files | Sidecar | Exit Gate |
|---|---|---|---|---|
| `RTS-W1` | Plan, Architecture & Detail Design | `doc/03_plan/compiler/perf/read_through_file_snapshot_carbon_plan_2026-12-08.md`, `doc/03_plan/agent_tasks/read_through_file_snapshot_carbon.md`, `doc/04_architecture/read_through_file_snapshot.md`, `doc/05_design/read_through_file_snapshot.md` | `N/A` | MDSOC boundaries, `O(K)` revalidation, SDN schema, and Carbon/closure invariants documented |
| `RTS-W2` | Core SCV Read-Through Snapshot | `src/lib/scv/read_through_snapshot_v1.spl` | `N/A` | `0` upfront reads, `0` Git execs, single-read pin, mid-run isolation, negative pin, UTF-8 fail-closed, SDN roundtrip, `O(K)` revalidation |
| `RTS-W3` | Compiler & BuildRunner Adapters | `src/app/compiler_entrypoint/read_through_source_loader_v1.spl`, `src/app/buildrunner/read_through_runner_snapshot_v1.spl` | `N/A` | Produces `ScvSourceWitnessV1` and `BuildInputV1` directly from opened files; `direct-env-runtime-guard.shs` PASS |
| `RTS-W4` | Specs, SPipe Manual & Native Probe Verification | `test/01_unit/lib/scv/read_through_snapshot_v1_spec.spl`, `test/03_system/compiler/build_perf/read_through_file_snapshot_spec.spl`, `doc/06_spec/03_system/compiler/build_perf/read_through_file_snapshot_spec.md` | `N/A` | Native probe via `simple-stage2-native.exe native-build` PASS (`disk_reads == K`, `pin_hits > 0`, `git_execs == 0`); `build-carbon-libs.shs --check-versions` (`16/16`, `0` cycles); `direct-env-runtime-guard.shs` PASS; `0` `.spl` under `doc/06_spec/` |

---

## 3. Mandatory Exit Gates

1. `sh scripts/build/build-carbon-libs.shs --check-versions` (`16/16` packs, `0` cycles).
2. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` (`PASS`).
3. `doc/06_spec` contains `0` `*_spec.spl` files.
4. Standalone native probe compiled with `simple-stage2-native.exe native-build` passes end-to-end on real temp files on disk (and probe artifacts are removed before commit).
5. Reviewed non-draft PR merged into `release/1.0.0`, remote branch deleted, and worktree pruned.
