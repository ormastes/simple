# `release/1.0.0` `todo_db.sdn` 3-Wave Carbon Plan (SimpleOS/QEMU Verification, SimpleOS/QEMU Completion, Windows-Only Closure)

**Date:** 2026-12-18  
**Planner:** Gemini 4 Carbon (`release/1.0.0`)  
**Scope:** Parallel execution & Tracking v2 §9 closure across `doc/08_tracking/todo/todo_db.sdn` on `release/1.0.0`

## Wave Architecture & Deconfliction Rules

1. **Sequential Wave PRs, Parallel Disjoint Worker Lanes:** Each wave fans out across isolated worktrees (`C:\dev\wt\rel100-w<N>-<lane>`) with zero shared writes to monolithic `doc/08_tracking/todo/todo_db.sdn`. Workers commit only disjoint code, test, script, and `doc/08_tracking/evidence/todo_wave<N>_<lane>_2026-12-18.md` changes, returning verified Tracking v2 payloads to the coordinator for a single atomic `todo_db.sdn` update and `.xxh3_<hash>.csm` reseal per wave.
2. **Environment Routing (`ubuntu-p2` `emergency_ro` & Host Binaries):**
   - Pure-Simple `.spl` specs run natively on deployed Windows Stage-4 `bin/release/x86_64-pc-windows-msvc/simple.exe` (`rc-1.0.0-rc.71`, SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`).
   - QEMU / OpenSBI / OVMF / AAVMF / LLVM-18 freestanding C gates run inside WSL `ubuntu-p2` with `TMPDIR=/dev/shm/rel100-tmp` and `/dev/shm/rel100-bin` LLVM-18 symlinks (`/usr/bin/llvm-*-18`), leaving `/home/dev/*`, `/tmp`, and concurrent `/dev/shm/{cargo-q1-ram,q1tmp,ws}` untouched.
   - Git-aware `.shs` hygiene/audit/reseal scripts run in Windows Git Bash inside the lane worktree.
3. **Tracking v2 §9 Honesty Gate:**
   - Every closed transition requires `confidence=reviewed`, non-`unknown` `applicability` (non-empty `root_owner_ref` + `review_ref` for `common`), `>= 1` acceptance criterion, zero `fail` receipts on accepted criteria, valid `pass` receipts (`source_sha`, `artifact_digest`, `executed_count > 0`, `environment_id`), and `todo_disposition=completed`.
   - Items whose linked `bugs_active` shard is still `status=open` are never closed unless all linked bug criteria are genuinely satisfied; hardware/external-host/grub-mkstandalone/sysroot-gated items transition from stale `open` to honest `blocked` / `verification_pending` with fresh empirical sub-gate receipts and concrete `todo_blockers`.

## Wave Schedule

| Wave | Goal | Parallel Lanes | Status |
|---|---|---|---|
| Wave 1 | SimpleOS & QEMU Bug-Fix Verification (& Fix If Failing) | `W1-A` (`1215, 1188, 1190, 905, 1425, 1368, 1555`), `W1-B` (`1159, 1189, 1246, 1367`), `W1-C` (`1160, 1243, 1162, 1184, 1276, 1402, 1424, 1441`), `W1-D` (`1277, 1467, 1471, 1444, 1446, 1363, 1359, 1194, 1196, 1197, 1198, 1203`) | Integrating -> PR |
| Wave 2 | SimpleOS & QEMU Related TODO Completion | `W2-A` (`444, 446, 448, 750`), `W2-B` (`1244, 804, 191, 192, 988, 991`), `W2-C` (`600, 601, 605, 606, 0, 184, 185, 187, 188, 302, 319, 345, 414, 585, 961`) | Next after Wave 1 merge |
| Wave 3 | Windows-Only Closure & Closed-Bug TODO Sweep | `W3-A` (`965, 1316, 986` + `std.bcrypt` `.len()`/`$2b$`), `W3-B` (`1275, 1517, 1220, 1245, 1470, 1348, 1349, 1350, 1438, 1554`), `W3-C` (`936, 948, 984, 782, 784, 785, 786` + driver rebox spec), `W3-D` (`440, 1226, 1253, 1319, 1342, 1362, 1420` + Windows queue audit) | Next after Wave 2 merge |
