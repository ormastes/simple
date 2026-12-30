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

## Wave 13–14 Execution Results (2026-12-27, Merged on `release/1.0.0`)

### Wave 13 — Fresh Pure-Simple Phase 3a Compiler (`file -> obj` ONLY)
- Fixed DictLit optional `value_type` lowering error: **PR `#21621`** (`f395e7ab1a4`).
- Compiled all 1,764 modules cleanly (`file -> obj`, `failed=0`, 1,646 `.o` files) and linked `FRESH_SIMPLE=/tmp/carbon-selfhost-w13b/phase3-a/simple` (`sha256: e20aa7ff2f7a7c5149fe6e2a2561536ff281a491af5f98daeefe632f97c658cf`) with LLVM-23 XRay runtime + refreshed `async_*`, `runtime_native.o`, and `runtime_cranelift_bridge_stub.o`.
- Smoke checks: `--version` (`Simple v1.0.0-rc.1`), `-c` (`w13-p3a-interp-ok`), `native-build --backend llvm` Hello World (`w13-p3a-hello-ok`).
- Incremental `syscall_shim_init_keepalive` check on `FRESH_SIMPLE` (`KEEPALIVE_RC=1`, `failed_modules=245`) surfaced 6 concrete `src/os` HIR/typecheck errors queued for Wave 15.

### Wave 14 — Parallel Verification & Closure Sweep
| Lane | Merged PR | Result |
|---|---|---|
| `C14-Seed` | **`#21628`** | **46 closed**, 13 held honestly (`3 fixed`, `10 VP`) against fresh Rust seed |
| `C14-A` | **`#21687`** | **1 closed** (`caret_cs_host_provider_exports_2026_10_11`), 3 held VP shards updated with Phase 3a receipts (`cli_unenforced_restriction_options` dropped due to upstream update) |
| `C14-B` | **`#21695`** | **28 closed** P1s (8 dual-spec + 20 standalone `native-build --backend llvm` fixtures), 60 held honestly at `fixed` |
| `C14-C` | **`#21683`** | 3 held SimpleOS P1 shards updated with Phase 3a verification logs (`simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23` verified closed on `FRESH_SIMPLE` and closed upstream in `#21670`; 4 other VP shards updated upstream in `#21679`) |
| `C14-D` | (applied in `C14-Sync`) | TODO `585`: `verification_pending` → **`open`** (`sandboxed_jit_spec.spl` fails unbound `rt_jit_sandbox_create`); TODOs `1246`, `1367`, `1397` held with fresh Phase 3a receipts (`1246`/`1367` queued for live OVMF boot in Wave 15) |

### Post-Wave-14 Live Tally (`release/1.0.0`, 4,647 shards, `UNPARSED=0`)
| Status | Pre-`#21628` (`4,645` shards) | Post-Wave-14 (`4,647` shards) |
|---|---:|---:|
| `closed` | 3,288 | **3,437** (+149 incl. concurrent merges) |
| `verification_pending` | 593 | **539** (-54; `VP_P01=212`) |
| `fixed` | 333 | **273** (-60; `FIXED_P01=67`) |
| `open` | 381 | **366** (-15; **`OPEN_P01=21`**, down from 58 replan start / 128 baseline) |
| `blocked` | 42 | **26** (-16) |
| `in_progress` | 6 | **5** |
| `verification` | 1 | **1** |

- **TODO DB (`1,344` rows after `C14-Sync`):** `886 closed`, `224 open` (+1 from `585`), `136 blocked`, `98 verification_pending` (-1 from `585`).
- **Next:** Wave 15 QEMU fix & closure campaign across RISC-V, ARM, and x86 (using OVMF, AAVMF, and OpenSBI firmware verified present on `thor`).

## Wave 15 — QEMU RISC-V, ARM, x86 & Shared-OS Results (2026-12-27, Merged)
- See [qemu_riscv_arm_x86_closure_plan_2026-12-27.md](qemu_riscv_arm_x86_closure_plan_2026-12-27.md) for the full Wave 15 ledger, real code fixes, live QEMU/AAVMF/OpenSBI boot receipts, and remaining follow-ups.
- Merged PRs: **`#21701`** (`W15-x86`), **`#21703`** (`W15-ARM`), **`#21708`** (`W15-Shared-OS`), **`#21714`** (`W15-RISCV`), and `W15-Sync` (this PR).
- Final post-Wave-15 live tally (`4,647` shards, `UNPARSED=0`): **`3,528 closed`**, `447 verification_pending` (`VP_P01=156`), `362 open` (`OPEN_P01=21`), `278 fixed` (`FIXED_P01=67`), `26 blocked`, `5 in_progress`, `1 verification`.
- TODO DB (`1,344` rows): `886 closed`, `224 open`, `136 blocked`, `98 verification_pending`.
