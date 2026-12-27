# Carbon Remaining Bug/TODO Closure Replan (`release/1.0.0`, 2026-12-27)

- **Branch:** `release/1.0.0`
- **Baseline SHA:** `a162cfc6531`
- **Host:** `thor` (`linux_aarch64`, 14 CPUs, 122 GiB RAM, 412 GiB free disk)
- **Prior plan:** [simpleos_qemu_bug_todo_closure_carbon_plan_2026-12-26.md](simpleos_qemu_bug_todo_closure_carbon_plan_2026-12-26.md)

## Host Capabilities Unlocked

| Capability | Status | Path / Details |
|---|---|---|
| Rust nightly seed toolchain | Available | `/home/yoon/.cargo/bin/{rustc,cargo}` (`rustc 1.100.0-nightly`, `cargo 1.100.0-nightly`) with pre-warmed `src/compiler_rust/target/{bootstrap,debug}` |
| Self-hosted pure-Simple build (`file -> obj`) | Available | `scripts/bootstrap/build-phase3-phase4.shs --phase=p3a --compile-mode=file` (`path-check` PASS) |
| Stage-4 runtime baseline | Available | `/tmp/sq2-rc-bin/simple` (`rc.87`) + `tools-1.0.0-rc.84.2` (`simple_build_runner`, `simple_test_runner`) |
| Cross-toolchains & QEMU 8.2.2 (6 arches) | Available | `/home/yoon/.local/simpleos-tools/bin/` + `/usr/lib/llvm-23/bin/clang` |
| Carbon library pack gate | Available | `scripts/build/build-carbon-libs.shs --check-versions` (16 packs) |

## Live Baseline on `origin/release/1.0.0` (`a162cfc6531`)

| Tracker | Count | Notes |
|---|---:|---|
| Open Essential P0/P1/SDK Bugs | **58** | `0` P0, `0` SDK, **`40` pure-Simple/non-Rust-seed P1**, **`18` Rust-seed P1** |
| Wave 10–11 Drained P1s Awaiting Closure | **32** | **`8 fixed`** + **`24 verification_pending`** |
| Repo-wide `fixed` Essential P1s | **87** | Includes the 8 Wave 10–11 `fixed` P1s |
| SimpleOS / QEMU Bugs (`131`) | `0 open` | `79 closed`, `1 fixed`, **`33 verification_pending`**, `18 blocked` |
| SimpleOS / QEMU TODOs (`34`) | `0 open` | `2 closed` (`1215`, `1402`), **`4 verification_pending`** (`585`, `1246`, `1367`, `1397`), `28 blocked` |

## Hard Invariants

1. **Strict `file -> obj` only:** `SIMPLE_FILE_WORKERS=1`, `SIMPLE_NATIVE_BUILD_THREADS=<N>`, `--compile-mode=file`. Never `SIMPLE_FILE_WORKERS=0`, `SIMPLE_FILE_WORKERS=2`, `--build-mode=phased`, `--compile-mode=shard`, `SIMPLE_HIR_SHARDING=1`, or `SIMPLE_MIR_SHARDING=1`.
2. **Never edit protected bootstrap scripts** (`scripts/bootstrap/build-phase3-phase4.shs`, etc.).
3. **Single-writer DBs:** Never edit frozen `doc/08_tracking/bug/bug_db.sdn`. Coordinator sync PRs own `todo_db.sdn` and plan docs.
4. **Carbon version gate & serial merge queue:** Every PR touching `src/compiler/**` or `src/lib/**` passes `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` after rebase.
5. **Honest CU-015 + Tracking v2 §9 closure:** Two distinct existing passing `_spec.spl` files, canonical `component_id`, `confidence=reviewed`, `root_owner_ref` + `review_ref` (for `common`), acceptance + passing receipts (zero `fail`), closure row, matching `.md` `Status: CLOSED (2026-12-27)`, and single resealed `.xxh3_*.csm` sidecar.
6. **Frozen-source trailers:** `Allow-Frozen-Legacy-Update: simple-os` (`src/os/**`), `Allow-Frozen-Legacy-Update: simple-os-examples` (`examples/09_embedded/simple_os/**`).

## Execution Waves

### Wave 12 — Drain All 58 Open Essential P1 Bugs + SimpleOS `fat32_core.spl` Fix (7 File-Disjoint Parallel Lanes)

| Lane | Worktree / Branch | Scope | Count |
|---|---|---|---:|
| `C12-A` | `simple-wt-c12-a` / `work/rel100-c12-a-mir-expr-20261227` | `50.mir/_MirLoweringExpr/{expr_dispatch,array_accessor_plain_v1}.spl` | 8 P1s |
| `C12-B` | `simple-wt-c12-b` / `work/rel100-c12-b-mir-switch-20261227` | `50.mir/_MirLoweringExpr/switch_operators_calls.spl` | 7 P1s |
| `C12-C` | `simple-wt-c12-c` / `work/rel100-c12-c-mir-stmts-calls-20261227` | `50.mir/{mir_lowering_stmts,_MirLowering/{declaration_enum_metadata_v1,module_lowering},_MirLoweringExpr/{method_calls_literals,enum_constructor_payload}}.spl` | 10 P1s |
| `C12-D` | `simple-wt-c12-d` / `work/rel100-c12-d-front-hir-types-fat32-20261227` | `10.frontend/**`, `20.hir/**`, `30.types/**`, `src/os/services/fat32/**` | 5 P1s + 1 SimpleOS VP |
| `C12-E` | `simple-wt-c12-e` / `work/rel100-c12-e-be-cli-rt-s2-20261227` | `70.backend/**`, `src/app/{cli,devhub}/**`, `src/runtime/runtime_native.c`, `.github/workflows/release.yml`, Stage-2 historical P1s | 10 P1s |
| `C12-F1` | `simple-wt-c12-f1` / `work/rel100-c12-f1-seed-hir-rt-20261227` | `src/compiler_rust/compiler/src/{hir,pipeline,runtime_bridge.rs}` | 9 P1s |
| `C12-F2` | `simple-wt-c12-f2` / `work/rel100-c12-f2-seed-mir-llvm-20261227` | `src/compiler_rust/compiler/src/{mir,codegen}` | 9 P1s |

### Wave 13 — Fresh Carbon `file -> obj` Self-Hosted Compiler Build + 613-Mod Keepalive Completion
- Build fresh `linux-aarch64` Phase 3a compiler from post-Wave-12 `origin/release/1.0.0` via `build-phase3-phase4.shs --phase=p3a --compile-mode=file --link-mode=one-binary --p2-bin=/tmp/sq2-rc-bin/simple --threads=6`.
- Verify native `file -> obj` Hello World build & execution.
- Complete the 613-module `syscall_shim_init_keepalive` `file -> obj` build (`SIMPLE_FILE_WORKERS=1`, `--threads=4`, persistent cache `/tmp/keepalive-obj-cache`).

### Wave 14 — Carbon Parallel Verification & Mass Closure Sweep
- `C14-A`: Verify & close Wave 10–12 drained compiler/MIR/HIR/SDK/runtime P1s (`8 fixed` + `24 VP` + Wave 12 pure-Simple fixes) on `FRESH_SIMPLE`.
- `C14-B`: Verify & close remaining `linux-aarch64` host-verifiable repo-wide `fixed` essential P1s.
- `C14-C`: Verify & close `thor`-verifiable SimpleOS/QEMU `verification_pending` bugs (`33` + `simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23` `fixed`).
- `C14-D`: Re-verify the 4 SimpleOS VP TODOs (`585`, `1246`, `1367`, `1397`) read-only -> `/tmp/sq-receipts/C14-D-todos.json`.
- `C14-Sync`: Apply TODO receipts, update live tallies and PR ledgers in both plan documents, verify all repo gates.

## Honest External Boundaries
Items requiring unavailable physical boards (KV260, StarFive VF2/JH7110, UP Squared, Cosmos+, Arduino UNO Q), missing external assets (`NotoSerifSC[wght].ttf`), off-host OS/GPU/X11/Xvfb environments, or unresolved compiler design Decisions remain honestly `blocked` or `verification_pending` with exact evidence receipts.
