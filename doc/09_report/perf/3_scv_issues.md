# 3 SCV Issues, Solutions, Pitfalls, and Sub-500ms Build Feasibility Report

**Date:** 2026-12-07 KST  
**Target branch:** `release/1.0.0` (audit baseline `df3c02f05a6c`)  
**Scope:** Live diagnostic receipts from Windows + status audit of SCV refresh, compiler worker dispatch, and runtime/linker paths, evaluating whether resolving the 3 observed SCV issues alone achieves `< 500 ms` compilation.

---

## 1. Current State: Lockless SCV Refresh Is Already Active

Lockless SCV refresh is **already implemented and active** on `release/1.0.0` (landed 2026-11-04; see `doc/05_design/compiler/scv/lockless_refresh.md` and `src/lib/scv/compile_source_inventory.spl`):

- **Removed file locks:** `refresh.lock`, `publication.lock` (inventory publish/revalidate/recover), `.simple/workarounds.sdn.lock`, and `.build-retention-v1.lock` were replaced with content-addressed immutable generation blobs (`generations/<sha256>.inventory`), lock-free fragment merge, and atomic `CURRENT` rename + CAS verification.
- **Remaining non-inventory lock:** `src/compiler/80.driver/action_graph/persisted_graph.spl` still holds a tracked `publication.lock` follow-up (`persisted_graph_publication_lock_2026-11-04`), outside inventory refresh.

**Key conclusion:** File-lock contention is **not** what makes `native-build` slow on `release/1.0.0` today.

---

## 2. Live Host Receipts (2026-12-07 KST, Windows)

Measured with `simple-stage2-native.exe` (`simple-bootstrap 1.0.0-rc.1`, `76,412,928 B`, SHA-256 `AFF0B5D1683BCC8F8DF33AFEF0FD16E65C6B4F099BB07E97843487FE5C1CD623`) on a 3-line Hello probe (`--source tmp/bp_live_probe/seed --entry tmp/bp_live_probe/seed/main.spl`, `SIMPLE_BUILD_MEMORY_RESERVE_BYTES=1073741824`, `SIMPLE_BUILD_TRACE=1`):

| Observation (`task-532`, `task-550`, `task-644`, `task-678`, `task-712`) | Measured Receipt |
|---|---|
| Full inventory decode triggered on 3-line Hello | stderr `[scv] decode progress=5000/46059` (`src/lib/scv/compile_source_inventory.spl:515`) |
| Child interpreter worker spawned | Parent `simple-stage2-native.exe` (`466.4 MB`) -> child `simple-stage2-native.exe run src/app/cli/native_build_worker.spl` (`176.9 -> 767.7 MB`) |
| Cold full C-runtime object compile (including GUI/GLFW) | `clang.exe --target=x86_64-w64-windows-gnu ... src/runtime/runtime_glfw.c -E -o .../runtime-objects-v1/.../tu_35.i`; `47` cached runtime files at `> 13 min` timeout |
| Concurrent host load during probe | Sibling session running `simple-stage3-rc75.exe` (`~20.0–23.8 GB` RAM) + parallel pre-push hooks |
| Matched Windows Go `1.27.4` under same load (`task-712`) | Seed cold `81,560.74 ms`; Hello repeat `p50=4,005.37 ms`; Hello fresh exe `p50=5,750.56 ms`; Hello fresh main `p50=7,801.54 ms` |
| Windows Bun `1.4.5` (`task-532`) | `bun run` `p50=1,410.84 ms`; `bun build` `p50=352.97 ms` (`144 B`); `bun build --compile` `p50=2,394.93 ms` (`115.4 MB`) |

---

## 3. The 3 SCV Issues: Solutions and Pitfalls

### Issue 1: Full 46,059-Row Inventory Decode Per Process (`src/lib/scv/compile_source_inventory.spl:493-542`)
Every cold/new-process `native-build` decodes all ~46,059 repo inventory rows even when `--source` restricts compilation to a tiny closure (`tmp/...`).

- **Tiered Solutions:**
  1. **Selector/prefix-projected decode (Wave 1, format-compatible):** Verify the blob SHA-256 once and decode only rows matching explicit `--source` + `SIMPLE_LIB` + witness prefixes (`compile_source_inventory_decode_projected_v1`), reducing decode work from `46,059` rows to `O(selected)`.
  2. **Prefix-sharded inventory + compact binary index:** Partition inventory blobs by top-level directory (`src/`, `test/`, `tmp/`) so small builds never read or hash a multi-MB repo-wide file.
  3. **Resident warm compiler daemon (Wave 4):** Keep decoded `CompileSourceAdmittedHandleV1` in memory keyed by the `< 1 KB` `CURRENT` pointer digest.
- **Pitfalls:**
  - *Canonicality bypass:* Untrusted/raw inventory decoders must still validate every row; projection must only skip non-matching rows when reading an **already-admitted immutable `CURRENT` generation**.
  - *Missed imports / negative lookups:* Over-narrow prefix filtering breaks transitive `SIMPLE_LIB` imports or misses newly created files that shadow an import. Always retain `--source`, `SIMPLE_LIB`, and recorded witness/negative-lookup paths.
  - *Blob hash floor:* Skipping line decode still pays SHA-256 hashing over the full ~6 MB blob on cold start until prefix sharding or a resident service is active.

### Issue 2: Cross-Process Incremental Admission & Warm Receipt Not Short-Circuiting Before Git/SCV Scans (`inventory_events.spl`, `source_authority.spl`, `native_build_warm_receipt.spl`)
Fresh processes trigger Git queries (`~1.06 s` in historical traces) and SCV admission (`~2.25 s` total) before checking whether the target's tiny dependency closure already has a valid exact artifact.

- **Tiered Solutions:**
  1. **Direct dependency-witness fast-path FIRST:** Check the target's warm receipt (`compiler_digest`, target/profile flags, cached output hash, directly read `O(closure)` witness files, negative-lookup paths, symlink targets) before spawning Git or decoding 46k inventory rows (`native_build_warm_try_early_restore_v1`). Exact repeat = `0` Git calls, `0` full decode.
  2. **Incremental changed-path feed & commit-only mode:** Use watch/journal events (`ScvIncrementalJournalV1`) or explicit commit-only mode so warm misses only re-hash modified paths.
  3. **Remove the remaining action-graph lock:** Convert `persisted_graph.spl` `publication.lock` to content-addressed blob + atomic rename.
- **Pitfalls:**
  - *Silent staleness (false cache HITs):* Relying on `mtime` alone misses rapid edits on coarse NTFS timestamps; omitting negative-lookup directory checks misses newly created shadowing files; omitting compiler/target/env digests causes ABI skew.
  - *Watcher overflow:* Large VCS operations (`git rebase`, `git checkout`) drop FS watch events; must latch overflow and fall back to bounded Git diff reconciliation.
  - *Dirty worktree vs `CURRENT`:* `CURRENT` alone cannot validate uncommitted local edits unless direct-on-disk witnesses are checked.

### Issue 3: Fixes Require a Rebuilt Stage 3/4 Binary — Plus Live `native_build_worker.spl` & `runtime_glfw.c` Overhead
Source fixes on `release/1.0.0` have no effect on `native-build` latency until compiled into a Stage 3/4 compiler binary, and live tracing exposed two non-SCV bottlenecks immediately downstream of SCV:
- Spawning `"simple.exe" run src/app/cli/native_build_worker.spl` pays interpreter startup + second multi-hundred-MB process overhead even for single-file Hello.
- `runtime_compiler.spl` compiles/links all ~54 C runtime objects including `runtime_glfw.c` even for console Hello.

- **Tiered Solutions:**
  1. **Stage 3→3 / Stage 4 self-hosted rebuild (`scripts/bootstrap/build-phase3-phase4.shs`):** Bake `W1`–`W4` fixes into a verified pure-Simple compiler binary (never trusting Stage 2 alone).
  2. **Wave 3/4B direct in-process fast path:** Execute small closures (`<= 4` modules) and exact cache hits directly in-process via `direct_fast_path_v1` + `PhaseSpanTrackerV1` instrumentation instead of spawning an interpreter child worker.
  3. **Wave 2/4B prebuilt stdlib + `rt_core` vs `rt_glfw` runtime split:** Prebuild/cache a minimal `libsimple_rt_core.a` archive for non-GUI apps, reserving `runtime_glfw`/audio objects for `rt_full` when GUI/audio symbols are referenced.
- **Pitfalls:**
  - *Bootstrap regression:* Always retain a known-good baseline binary and verify real Hello compile + execution on Stage 3 before Stage 3→4.
  - *Mixed-ABI cache keys:* Splitting `rt_core` vs `rt_full` must bind the runtime feature profile into the `runtime-objects-v1` / link-recipe cache key (fail closed to `rt_full` if symbol detection is uncertain).
  - *Host contention skew:* Concurrent multi-GB builds inflate even Go 1.27.4 to `4.0–7.8 s` on this machine; benchmark parity requires matched quiet-host runs or explicit load attribution.

---

## 4. Honest Answer: If Those 3 SCV Issues Are Solved, Can It Compile in `< 0.5 s`?

Split cleanly by workload, using the repository's historical measured baseline (`14.430 s` WSL fresh Hello on warm runtime; `2.733 s` inside worker = `~2.451 s` compile + `0.282 s` link; `11.697 s` = `81.1%` outside worker; `2.3 ms` cached artifact restore):

| Scenario (Quiet Host, Warm Runtime/Libs, Rebuilt Stage 3/4) | `< 500 ms` Achievable? | Honest Breakdown & Bottleneck Math |
|---|---|---|
| **Exact repeat** (no source changes) | **YES — ~20–100 ms** | Solving #2 + #3 skips Git (`0`), full 46k decode (`0`), child worker spawn (`0`), and link (`0`), leaving process startup + `O(closure)` witness stat/hash + restore (`2.3 ms` historical restore). |
| **Fresh Hello** (edited `main.spl`) from **SCV fixes alone** | **NO — still ~2.7–3.0 s** | Eliminating all 3 SCV issues collapses the `~11.7 s` outside-worker / SCV / admission / child-spawn overhead toward `< 100 ms`, **but `2.733 s` (`~2.451 s` compile + `0.282 s` link) remains inside the compiler & linker (`~5.5×` over `500 ms`)**. |
| **Fresh Hello** combining **SCV (#1–#3) + Prebuilt Carbon Libs / `rt_core` (Wave 2) + Direct In-Process Compiler & Linker Opt (Wave 3 + 4B)** | **Target path to `< 500 ms`** | Requires keeping outer/SCV overhead `<= 50–100 ms`, single-file parse/HIR/MIR/codegen `<= 250 ms` (no stdlib parsing, no `native_build_worker.spl` spawn), and `rt_core` archive + cached linker recipe (`lld`/`mold`/internal ELF) `<= 150 ms` on an unloaded host. |
