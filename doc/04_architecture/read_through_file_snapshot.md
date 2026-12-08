# Architecture — Zero-Overhead Read-Through On-Demand File Snapshot

**Date:** 2026-12-08
**Status:** Accepted (`release/1.0.0`)
**Plan:** [read_through_file_snapshot_carbon_plan_2026-12-08.md](../03_plan/compiler/perf/read_through_file_snapshot_carbon_plan_2026-12-08.md)
**Detail Design:** [read_through_file_snapshot.md](../05_design/read_through_file_snapshot.md)

---

## 1. MDSOC Module Boundaries

```mermaid
flowchart TD
    BR["src/app/buildrunner/read_through_runner_snapshot_v1.spl\n(BuildInputV1 & reuse adapter)"] --> SCV["src/lib/scv/read_through_snapshot_v1.spl\n(ReadThroughSnapshotSessionV1 & O(K) revalidation)"]
    CE["src/app/compiler_entrypoint/read_through_source_loader_v1.spl\n(ScvSourceWitnessV1 & text source adapter)"] --> SCV
    SCV --> IO["std.nogc_sync_mut.io.file_ops / dir_ops / external_text_io\n(file_read_under_root_bytes, NOFOLLOW)"]
    SCV --> COMMON["std.common.{crypto.sha256, text_bytes, sdn.*}"]
    SCV --> WITNESS["std.scv.source_witness_v1 / compile_source_inventory_core"]
    BR --> BMC["std.common.build_manager.contracts (BuildInputV1)"]
```

- **`src/lib/scv/read_through_snapshot_v1.spl`:** Owns session lifecycle, path confinement, single-read byte loading, fail-closed UTF-8 verification, in-session byte pinning, negative-lookup pinning, telemetry counters, SDN read-set manifest serialization, and `O(K)` warm revalidation. Has zero knowledge of compiler drivers or build schedulers.
- **`src/app/compiler_entrypoint/read_through_source_loader_v1.spl`:** Translates read-through session loads and pinned entries into compiler-ready text and `ScvSourceWitnessV1` records (`exact-file-v1`, `"observed"` / `"complete"`).
- **`src/app/buildrunner/read_through_runner_snapshot_v1.spl`:** Translates read-through session loads and pinned entries into `BuildInputV1` records (`path`, 64-hex `digest`) and warm reuse checks (`runner_read_through_can_reuse_v1`).

---

## 2. Security & Correctness Invariants

| # | Invariant | Enforcement Mechanism |
|---|---|---|
| 1 | **Zero upfront work & zero Git execs** | `read_through_snapshot_open_v1` only verifies `dir_is_real_no_follow(root)`. No `dir_walk`, no `git` invocation, no upfront file reads (`upfront_reads == 0`, `git_execs == 0`). |
| 2 | **No symlink escape** | Every read routes through `file_read_under_root_bytes(root, rel, max_bytes)` which walks each directory component and the leaf with `NOFOLLOW`, rejecting reparse points/symlinks (`under-root-link` -> `Err("symlink-escape:<rel>")`). Paths are validated against `..`, leading `/`, `\`, `:`, `|`, `\0`, `\r`, `\n`, and VCS/internal dirs (`.git`, `.scv`, `.jj`, `.simple`). |
| 3 | **Bounded bytes & entry count** | File reads enforce `max_file_bytes` (`<= 64 MiB` default) inside the runtime descriptor loop before full allocation; sessions enforce `READ_THROUGH_MAX_ENTRIES_V1 = 32768`. |
| 4 | **Fail-closed UTF-8 on `.spl`/`.shs`/`.sdn`** | Before pinning any `.spl`, `.shs`, or `.sdn` file, raw bytes must pass `utf8_bytes_valid` (and `io_legacy_utf8` fallback). Invalid UTF-8 fails closed (`Err("invalid-utf8:<rel>")`) without pinning. |
| 5 | **Mid-run edit isolation via pinned bytes** | On first successful read of `rel`, exact bytes, `content_id`, `byte_len`, `observation_digest`, and `mtime_s` are pinned in `ReadThroughSnapshotSessionV1`. Any subsequent read in the same session returns a fresh defensive copy of the pinned bytes (`pin_hits += 1`, `disk_reads += 0`), completely isolating the run from concurrent disk edits or deletions. |
| 6 | **Negative-lookup pinning** | If `rel` is confirmed absent on first lookup (`open failed` and `not file_exists`), it is pinned as `present: false` with a canonical `simple/scv-absent-file/v1` observation digest (`negative_pins += 1`). Subsequent lookups return the pinned absence (`negative_hits += 1`) without re-reading disk; `O(K)` revalidation checks that pinned absent paths remain absent. |
| 7 | **Transient-scope & facade compliance** | Zero module-global array caches (all state is caller-owned inside `ReadThroughSnapshotSessionV1`); zero raw `rt_env_get`/`rt_process_run` calls. |
