# Wave O Lane 2 — MIR Before-Advice Struct Param Copy Ordering, Loader Hot-Swap State Migration, and Stage-2 Interpreter ABI Audit (2027-01-02)

## Environment & Binaries
- **Lane / Branch:** `rel100-wO-lane2` (`work/rel100-wO-lane2-before-hotswap-abi`)
- **Worktree:** `/home/yoon/dev/wt-rel100-wA-lane2`
- **Host:** `linux_x86_64`
- **Admitted Stage-2 LLVM Binary (`S2_WM2`):** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wM2_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `source_sha`: `f93d6ac92b2434a926ab648890eca4039f73b76e`
  - `candidate_sha256`: `e4579aced2c94bd78b0129a45d5aa2fc8297fd2c553fde1c38a66a456f6d5a07`
- **Worktree Bootstrap Seed (unit & `native_ir_output` LLVM AOT specs):** `build/stage2_wBC_out/rust-cargo-target-e08db560b6d2/x86_64-unknown-linux-gnu/bootstrap/simple`
  - `sha256`: `e05313fa8b9261b99d22abbb0bbc2fe1d2da55a1eac21d9bcb7ccf53d3209d51`

---

## Summary of Targets

| # | Bug ID | Sev | Component | Status Transition | Summary |
|---|---|---|---|---|---|
| 1 | `before_advice_runs_before_struct_param_copy_2026-12-31` | P2 | `compiler.mir` | `open -> verification_pending` (`blk_wO_lane2_stage2_rebuild_mir`) | Disabled read-only-leaf entry-copy elision when `advice_follows` is true, split a dedicated `aop_body_entry` block after parameter copies in `function_lowering.spl`, and routed execution-before advice (`inject_before_advice` + denying `Before` placement) to `aop_body_entry`. |
| 2 | `hot_swap_state_migration_has_no_loader_caller_2027-01-02` | P2 | `compiler.loader` | `open -> verification_pending` (`blk_wO_lane2_stage2_rebuild_loader`) | Added loader-owned `module_states` and staged `hot_swap_migrations` to `ModuleLoader` (`module_loader_compat.spl`), exported `hot_swap_slot_load_state`, wired `hot_swap_try_migrate` into `_reload_with_intent_and_migration`, and verified fail-closed rejection and rollback of image + ABI pin + state snapshot. |
| 3 | `stage2_run_unbound_rt_exit_and_thread_spawn_isolated_2026-12-23` | P3 | `compiler.codegen` | `open` (held honestly on `blk_c11_hir_interp_thread_isolation`) | Live `S2_WM2` confirmed `rt_exit(0)`, `rt_exit(7)`, and cooperative-green fanout probe (`RC=0`) all work; `rt_thread_spawn_isolated` remains explicitly fail-closed (`interpreter_run_abi_tcp_thread_spec.spl` 9/9 PASS; live `S2_WM2` `RC=1`) because 30+ process-wide mutable HIR interpreter globals prevent safe OS-thread re-entry and synchronous inline faking would deadlock channels/barriers/loopback accept. |

---

## 1. `before_advice_runs_before_struct_param_copy_2026-12-31` (`open -> verification_pending`)

### Root Cause
1. `site_j_keeps_struct_entry_copy_v1` (`src/compiler/50.mir/_MirLowering/returned_struct_free_structs_v1.spl`) skipped the by-value struct entry copy for read-only leaf functions (`struct_param_read_only_leaf_v1`) even when `self.advice_follows` was true. Woven `before`/field advice runs user code inside the callee and can mutate the caller's variable.
2. `inject_before_advice` and denying `AspectPlacementKindV1.Before` placement (`src/compiler/50.mir/mir_aop_injection.spl`) unconditionally prepended the advice call at index `0` of `entry_block`, ahead of the by-value struct/trait parameter copy prologue. Even with an entry copy materialized, `before` advice mutated the caller's variable before the copy ran, so `reads(shared)` observed `105` instead of `5`.

### Fix
- `src/compiler/50.mir/_MirLowering/returned_struct_free_structs_v1.spl`: gated read-only-leaf elision in `site_j_keeps_struct_entry_copy_v1` on `not self.advice_follows`.
- `src/compiler/50.mir/_MirLowering/function_lowering.spl`: tracked `has_param_copy_prologue` on by-value struct and trait copies; when `self.advice_follows and has_param_copy_prologue`, split a dedicated `aop_body_entry` block immediately after the parameter-copy prologue and refill-slot init before lowering the body (zero MIR change when `advice_follows == false`).
- `src/compiler/50.mir/mir_aop_injection.spl`: added `_aop_before_entry_block_id(func)` selecting `aop_body_entry` when present (falling back to `entry_block`), updated `inject_before_advice` and denying `Before` placement to target it, and preserved `is_before_entry` body-defer suppression in `_inject_denying_advice_labeled`.

### Verification Evidence
- **Pre-fix RED (live `S2_WM2 native-build --backend llvm`):** exact reproducer from `doc/08_tracking/bug/before_advice_runs_before_struct_param_copy_2026-12-31.md` printed **`105`** (expected `5`).
- **Post-fix GREEN (real `CompilerDriver` + `weave_aop_for_explicit_compilation()` + `MirToLlvm` + `native_ir_output`):**
  - `test/01_unit/compiler/mir/before_advice_struct_param_copy_repro_spec.spl`: **2/2 PASS** (both read-only leaf `reads` and non-leaf `reads_copied` print `5 then 105`)
  - `test/01_unit/compiler/mir/before_advice_struct_param_copy_prevention_spec.spl`: **6/6 PASS** (`aop_body_entry` placement, multi-priority `ABR:5:115`, denying `Before`, no-prologue fallback, no-advice zero-copy leaf preservation)
  - `test/01_unit/compiler/mir/struct_param_advice_copy_native_spec.spl`: **4/4 PASS**
  - `test/01_unit/compiler/mir/aop_injection_spec.spl`: **25/25 PASS**
  - `test/01_unit/compiler/mir/aop_denied_advice_defer_native_spec.spl`: **8/8 PASS**
  - `test/01_unit/compiler/mir/aop_denied_result_native_spec.spl`: **5/5 PASS**
- **Status:** `verification_pending` (`blk_wO_lane2_stage2_rebuild_mir` awaiting Stage-2 LLVM rebuild of `compiler_mir 2.327.0`).

---

## 2. `hot_swap_state_migration_has_no_loader_caller_2027-01-02` (`open -> verification_pending`)

### Root Cause
- `hot_swap_try_migrate` in `src/compiler/99.loader/hot_swap_pin.spl` had zero callers anywhere in `src/compiler/99.loader/`.
- `ModuleLoader` in `src/compiler/99.loader/module_loader_compat.spl` did not own per-module state snapshots (`moduleloader_pin_hot_swap` always called `hot_swap_slot_load` with `[]`) and `reload_with_intent` only invoked `hot_swap_try`, refusing every ABI change.

### Fix
- `src/compiler/99.loader/hot_swap_pin.spl`: exported `hot_swap_slot_load_state` alongside `hot_swap_slot_load` and updated stale comment.
- `src/compiler/99.loader/module_loader_compat.spl`:
  - Added `module_states: Dict<text, [u8]>` and `hot_swap_migrations: Dict<text, HotSwapMigration>` on `ModuleLoader`.
  - Added `moduleloader_pin_hot_swap_with_state`, `moduleloader_set_module_state`, `moduleloader_module_state`, `moduleloader_register_hot_swap_migration`, and `moduleloader_reload_with_migration` (plus `ModuleLoader.reload_with_migration` and `_reload_with_intent_and_migration`).
  - Wired ABI-migrating reloads to invoke `hot_swap_try_migrate` before unload, sync `module_states[path]` from the committed generation on `LoadResult.Success`, consume one-shot registered migrations on success, fail closed on invalid ABI/iface/transform/unpinned paths, roll back generation + image + ABI pin + state snapshot via `hot_swap_rollback` when post-swap load fails, and clean up `module_states`/`hot_swap_migrations` on unload/release.
- Updated `doc/05_design/compiler/hot_swap/hot_swap_identity_pin_2026-11-23.md`.

### Verification Evidence
- **Pre-fix RED:** `grep -rn "hot_swap_try_migrate" src/compiler/99.loader/` returned zero callers outside `hot_swap_pin.spl`.
- **Post-fix GREEN:**
  - `test/01_unit/compiler/loader/hot_swap_loader_state_migration_repro_spec.spl`: **2/2 PASS**
  - `test/01_unit/compiler/loader/hot_swap_loader_state_migration_prevention_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/loader/hot_swap_migration_spec.spl`: **7/7 PASS**
  - `test/01_unit/compiler/loader/hot_swap_loader_wiring_spec.spl`: **7/7 PASS**
  - `test/01_unit/compiler/loader/hot_swap_compat_repin_spec.spl`: **1/1 PASS**
  - `test/01_unit/compiler/loader/hot_swap_unload_release_spec.spl`: **3/3 PASS**
- **Status:** `verification_pending` (`blk_wO_lane2_stage2_rebuild_loader` awaiting Stage-2 rebuild of `compiler_driver 1.166.0`).

---

## 3. `stage2_run_unbound_rt_exit_and_thread_spawn_isolated_2026-12-23` (`open`, held honestly)

### Audit & Live `S2_WM2` Verification
- `src/compiler/70.backend/backend/interpreter_run_abi.spl:3759` already binds `rt_exit`, `rt_cli_exit`, and `exit`.
- **Live `S2_WM2 run` probes:**
  - `probe_rt_exit0.spl` (`rt_exit(0)`): **`RC=0`** (0 unbound extern errors)
  - `probe_rt_exit7.spl` (`rt_exit(7)`): **`RC=7`** (exact exit code propagation)
  - `bug3_coop_probe.spl` (cooperative-green 4-worker fanout ending in `rt_exit(0)`): **`COOP_PROBE_OK ran=4 got=4309306634`**, **`RC=0`**
  - `bug3_thread_repro.spl` (`rt_thread_spawn_isolated(\: 42, nil)`): **`RC=1`**, `unbound extern function: rt_thread_spawn_isolated (no runtime binding)`
- **Unit spec verification:** `test/01_unit/compiler/backend/interpreter_run_abi_tcp_thread_spec.spl` **9/9 PASS** (explicitly pins fail-closed `None` for `rt_thread_spawn_isolated` and `rt_thread_spawn_isolated_with_args`).
- **Blocker:** `blk_c11_hir_interp_thread_isolation` remains genuine — 30+ process-wide mutable globals across `interpreter_calls.spl`, `interpreter_places.spl`, `fault_detection.spl`, and `interpreter_run_abi.spl` plus non-thread-safe `Environment`/`ObjectStore`/`RefStore`/`InterpModuleIndex` (`env.spl`) prevent safe OS-thread re-entry, and synchronous inline faking would deadlock channels, barriers, and loopback TCP listeners. Row remains **`open`** honestly.

---

## Carbon Pack Version Bumps & Gate Results
- `config/build/carbon_lib_packs.sdn`: bumped `compiler_mir` (`2.326.0 -> 2.327.0`) and `compiler_driver` (`1.165.0 -> 1.166.0`).
- All modified `.sdn` files resealed via `scripts/check/reseal-sdn-crc32.shs`, and all mandatory repo/tracking/Carbon/audit gates verified PASS before PR merge.
