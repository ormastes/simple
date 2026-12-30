# Wave 5B Evidence — Windows Phase 3a/3b 12 GiB Worker RSS Attribution (TODO #1249, 2026-12-23)

- **TODO:** `#1249` (`P3`, `platform_specific`, `host_os=windows`) — **closed (`completed`)**
- **Bug:** `hir_worker_12gb_rss_and_silent_kb_override_2026-12-13` (`P3`) — **blocker `blk_phase3b_12gb_hir_rss_attribution_20261213` cleared**; honestly kept `verification_pending` under `blk_win_post_rc75_live_verify_20261218` awaiting post-`rc.75` Stage 4 live `source=per-pid-commit` check.
- **Source SHA:** `f34a6f1a1336f147777e3c8660f5b9867dbf982a`
- **Phase 3a Producer Binary:** `C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost/phase3-a/simple.exe`
  - **Size:** `124,051,456` bytes (`Simple v1.0.0-rc.1`)
  - **SHA-256:** `66a954badd2d8256bacdff5fa3aaa0f88faa0ef755561601dfdc71dbcb9f24cd`
- **Log Source:** `C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost-p3b/logs/stage3-b-inc-observer.log` (`SIMPLE_PHASE_RSS=1`, `SIMPLE_WINDOWS_ABI=msvc`, `SIMPLE_LINKER_FLAVOR=msvc`, `--threads 2`, `workers=1`, `unit picked=32`)

## Admission & Effective Budget vs Override

```text
[hir-shard] admission SIMPLE_HIR_SHARD_WORKER_KB=26214400 source=override recorded_kib=0 budget_kib=26214400
[hir-shard] admission worker estimate=26214400 kB (coordinator peak 1112916 kB reserved for the coordinator only); warmup pool only, RSS guard authoritative
[shard] threads=1 (requested 2, host max_threads bound=2, available=49866088 kB, tree budget=37748736 kB (declared 0 kB, cgroup memory.max 0 kB), worker budget=26214400 kB, parent peak=1112916 kB)
[file-worker] workers=1 hir_ledger=.../queue-19440-0 mir_ledger=.../mir-queue-19440-0
[file-worker] tree budget: 36635820 kB for workers beside a 1112916 kB coordinator (whole-tree budget: SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB, default 6 GiB, bounded by cgroup memory.max and host RAM)
```

- Requested override `SIMPLE_HIR_SHARD_WORKER_KB=26214400` (`25.00 GiB`) won cleanly over `recorded_kib=0` (`source=override`), with explicit provenance logged at HIR admission.
- Because the whole-tree budget (`37,748,736 KiB` = `36.00 GiB`) minus coordinator peak (`1,112,916 KiB` = `1.06 GiB`) left `36,635,820 KiB` (`34.94 GiB`) for workers, admission correctly selected `threads=1` (`1 * 25.00 GiB <= 34.94 GiB < 2 * 25.00 GiB`).

## Phase-by-Phase Worker RSS Attribution (Peak 32-Unit Chunk)

Chunk window in `stage3-b-inc-observer.log`: line `240302` (`[file-worker] unit picked=32`) through peak spike at line `245894`.

| Phase | Max Live RSS (`rss_kib`) | Max Peak RSS (`peak_kib`) | Timestamp / Marker |
|-------|--------------------------|---------------------------|--------------------|
| `phase2:surface` | `3,438,460 KiB` (`3.28 GiB`) | `3,587,688 KiB` (`3.42 GiB`) | `+154052ms` (`phase2:surface:registry:freeze:done`) |
| `phase2:parse` | `3,243,532 KiB` (`3.09 GiB`) | `3,587,688 KiB` (`3.42 GiB`) | `+156903ms` (`phase2:parse:returned`) |
| `phase3:hir` / `hir_typecheck` | `4,775,816 KiB` (`4.55 GiB`) | `4,959,784 KiB` (`4.73 GiB`) | `+402543ms` (`phase3:hir_typecheck:done`) |
| `aot:mir_setup` | `5,236,540 KiB` (`4.99 GiB`) | `5,517,540 KiB` (`5.26 GiB`) | `+412733ms` (`aot:mir_setup:struct_prescan`) |
| `mir_verify` | `8,208,488 KiB` (`7.83 GiB`) | `10,949,728 KiB` (`10.44 GiB`) | `+538389ms` (`mir_verify:module:done`) |
| `aot:staged_codegen` / `native_compile` | `8,346,468 KiB` (`7.96 GiB`) | `10,949,728 KiB` (`10.44 GiB`) | `+604941ms` (`aot:staged_codegen:batch:native:done`) |
| **`aot:lower_to_mir`** | **`10,212,112 KiB` (`9.74 GiB`)** | **`13,347,084 KiB` (`12.73 GiB`)** | **`+669030ms` (`aot:lower_to_mir:module:start`)** |

## Exact Peak Spike Attribution (`12.73 GiB`)

```text
+613004ms aot:lower_to_mir:module:start idx=856 module=compiler.mir._MirLoweringExpr.switch_operators_calls rss_kib=8351988 peak_kib=10949728 retained_objs=2
+661915ms aot:lower_to_mir:module:done  idx=856 module=compiler.mir._MirLoweringExpr.switch_operators_calls functions=248 rss_kib=10196000 peak_kib=13347084 retained_objs=3
```

- **Conclusion:** The historical `~12 GiB` (`11.9-12.73 GiB`) worker RSS is **NOT** caused by HIR lowering (`4.73 GiB` peak). The peak accumulates across `aot:mir_setup` (`5.26 GiB`), `mir_verify` / `aot:staged_codegen` (`10.44 GiB`), and peaks during **`aot:lower_to_mir`** on **`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`** (`248` functions), which jumped live RSS by **`+1.76 GiB`** (`8,351,988 -> 10,196,000 KiB`) and `peak_kib` by **`+2.29 GiB`** (`10,949,728 -> 13,347,084 KiB` = `12.73 GiB`).
- Note: `P3a` (`stage3`) emitted `[hir-shard] admission ... source=override` and has not yet emitted `source=per-pid-commit` because `recorded_kib=0` (fresh ledger with override); Stage 4 live verification of `source=per-pid-commit` warning remains tracked honestly under bug blocker `blk_win_post_rc75_live_verify_20261218`.
