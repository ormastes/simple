# Carbon Plan — Zero-Overhead Read-Through On-Demand File Snapshot

**Date:** 2026-12-08
**Target Branch:** `release/1.0.0` (worktree `C:\dev\wt-bp\read-through-snapshot`)
**Scope:** On-demand, zero-upfront-scan, read-through file snapshot and `O(K)` warm revalidation for SCV, compiler source loading, and BuildRunner/test-runner input binding.

---

## 1. Problem Statement: `O(N)` Upfront Decode vs `O(K)` On-Demand Read-Through

Full-repository SCV inventory acquisition decodes and verifies up to `N = 50,834` repository entries upfront before compiling or running a narrow target touching only `K` files (often `K <= 20`, e.g., a hello binary, single-package build, or focused unit test). Even with projected decoding (`compile_source_inventory_read_projected_v1`), cold/unindexed paths still pay pointer/inventory lookup, Git subprocess probes, or broad manifest materialization before the first source byte is requested.

| Metric | Upfront Full-Repo SCV Path | Zero-Overhead Read-Through Snapshot (`RTS-V1`) |
|---|---|---|
| Upfront file reads (`open`) | `O(N)` (`~50,834` rows / pointer + manifest) | `0` (`upfront_reads == 0`) |
| Upfront Git subprocesses | `>= 1` on cold/reconcile | `0` (`git_execs == 0`) |
| Disk reads for `K` opened files | `>= K` + inventory/manifest overhead | Exactly `K` (`disk_reads == K`, single-read pin) |
| Repeat read of same file in run | Memo/handle lookup or re-read | `0` disk reads (`pin_hits += 1`, mid-run edit isolated) |
| Warm revalidation complexity | Re-probe / generation compare | `O(K)` over sealed read-set manifest (`K` entries only) |
| Manifest serialization format | Mixed text/SDN | SDN default (`simple.read-through-manifest/v1`) |

---

## 2. Carbon 16-Pack Boundary Analysis

Audited against [config/build/carbon_lib_packs.sdn](../../../../config/build/carbon_lib_packs.sdn) (`schema: simple.carbon-lib-packs/v1`):

- **Pack edits:** `0` edits to `config/build/carbon_lib_packs.sdn`.
- **New cycles:** `0` cycles (`build-carbon-libs.shs --check-versions` remains `16/16` packs, `0` cycles).
- **`simple_common` & `scv` separation:**
  - `src/lib/scv/read_through_snapshot_v1.spl` lives in `src/lib/scv` (outside the 16 pack roots) and depends strictly downward on `simple_common` (`std.common.crypto.sha256`, `std.common.text_bytes`, `std.common.sdn.*`, `std.common.build_manager.contracts` via callers) and `simple_nogc_sync_mut` (`std.nogc_sync_mut.io.file_ops`, `std.nogc_sync_mut.io.dir_ops`, `std.nogc_sync_mut.io.external_text_io`, `std.nogc_sync_mut.fs.host_path`) plus existing `std.scv.*` (`compile_source_inventory_core`, `source_witness_v1`).
  - `simple_common` (`src/lib/common`) is completely untouched (`0` new symbols, `0` semver/ABI delta).
  - `src/app/compiler_entrypoint/read_through_source_loader_v1.spl` and `src/app/buildrunner/read_through_runner_snapshot_v1.spl` are leaf application adapters sitting above `src/lib/scv`, `simple_common`, and `simple_nogc_sync_mut`.

---

## 3. Slim-Core Closure Impact

- **`default_composition.spl` (`DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`):** `0` imports added; `0` impact.
- **`src/app/cli/main.spl` (`CLI_MAIN_CLOSURE_CEILING = 1669`):** The new modules (`read_through_snapshot_v1.spl`, `read_through_source_loader_v1.spl`, `read_through_runner_snapshot_v1.spl`) are additive and are **not** imported by `src/app/cli/main.spl` or `src/compiler/15.blocks/blocks/default_composition.spl`, keeping `CLI_MAIN_CLOSURE_CEILING` and `DEFAULT_COMPOSITION_CLOSURE_CEILING` at `+0`.

---

## 4. Safety & Transient-Scope Compliance

1. **No direct runtime calls:** Uses facades only (`file_read_under_root_bytes`, `file_exists`, `file_modified_time`, `dir_is_real_no_follow`, `io_legacy_utf8`, `utf8_bytes_valid`). `scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` pass.
2. **Transient-scope safe:** `0` module-global mutable array caches; all session state lives inside the caller-owned `ReadThroughSnapshotSessionV1` instance.
3. **Fail-closed security:** Path traversal rejection, component-wise `NOFOLLOW` symlink escape rejection (`under-root-link`), bounded file reads (`64 MiB` default), strict UTF-8 rejection on `.spl`/`.shs`/`.sdn`, mid-run edit isolation via pinned bytes, negative-lookup pinning, and `0` Git subprocess executions.
