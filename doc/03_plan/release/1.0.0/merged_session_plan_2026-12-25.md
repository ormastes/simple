# Release 1.0.0 merged plan (two non-`/goal` Claude sessions)

25 December 2026 KST. Base: `ormastes/simple` `release/1.0.0` @ `b23c1657011`.

This plan consolidates the two local Claude sessions that do **not** have `/goal`
active (the other five inspected sessions have `/goal` set: Phase 3 build peer
`1609577`, Subsystem Plan 4 `1711306`, SimpleOS/seed peer `1857306`, PR-landing
peer `2368206`, and bug/todo lane `3072833`).

## Progress update (25 December 2026, Batches 1–3)

All actionable non-overlapping items from both non-`/goal` sessions have been
completed and landed. This section supersedes older statuses below.

### Landed PRs

| Repo | PR | Merge SHA | Summary |
| --- | --- | --- | --- |
| `ormastes/simple` | `#20699` | `73231084395` | Added this merged session plan document. |
| `ormastes/simple` | `#20700` | `c7616aaa6c0` | Session A: generic-class dict `f64`/`f32` `T?` decode fix (`compiler_mir` `2.109.0`, `7/7` new spec, `24/24` related MIR specs, `131/131` local tier). Updated `native_generic_class_dict_get_float_or_record_2026-12-25.sdn` (remains `open` for remaining shapes) and added `native_generic_class_method_some_of_local_times_eight_2026-12-25.sdn`. |
| `ormastes/simple-os` | `#300` | `b546999e` | Session B: replaced the two remaining `== nil` optional checks in `kernel/ipc/syscall_device_bar.spl` with `not .is_some()` (CI green). |
| `ormastes/simple` | `#20702` | `6e67748a0df` | Session B: byte-identical frozen backport of `simple-os#300` (`Allow-Frozen-Legacy-Update: simple-os`, specs `5/5` and `1/1`). |
| `ormastes/simple` | `#20701` | `9361c0b2246` | Tracking hygiene: repaired corrupted 235-char `bug_investigation_logs` in `native_int_into_f64_enum_payload_refused_2026-12-24.sdn` and closed `generic_decode_count_specs_red_on_release_2026-12-24.sdn` with verified receipts (`79/79` pass on `linux_aarch64` seed). |
| `ormastes/simple` | `#20706` | `3f013313edd` | Session A: extended Result payload record check strictly in `mir_lowering_stmts.spl` to plain field, array-element, and dict-value assignments (`compiler_mir` `2.110.0`, `43/43` specs pass; `native_result_of_another_record_through_field_list_arg_return_2026-12-25.sdn` kept `open` for remaining call-arg/return/if-arm/namesake cases). |
| `ormastes/simple-os` | `#306` | `2d5fe473` | Session B: call `release_task_devices` after all 11 `exit_task_by_id` sites in `arm32`, `arm64`, `riscv32`, `riscv64`, and `x86_32` spawn loaders, matching `x86_64_fs_exec_spawn.spl`. |
| `ormastes/simple` | `#20708` | `449f9d3c84e` | Session B: byte-identical frozen backport of `simple-os#306` (`Allow-Frozen-Legacy-Update: simple-os`, `arm64_fs_exec_launch_capability_spec.spl` `5/5`; `riscv64_fs_exec_spawn_spec.spl` `0/1` identical on base). |
| `ormastes/simple` | `#20713` | `eea73555e25` | Session A: recover concrete `TupleLit` payload witness in `untyped_result_ctor_payload_witness` (`switch_operators_calls.spl`, body-only change, no pack bump). `native_untyped_result_f32_tuple_payload_exits_97_2026-12-25.sdn` moved to `verification_pending` (`4/4` new spec, `2/4` failed with exit 97 on base; `46/46` specs pass). |

### Resolved / closed-out without code changes

- **Already-tracked Session B bug rows:** `simpleos_x86_64_server_start_missing_methods_2026-12-24.sdn` (`create_user_task_from_bytes_with_args_pid`) and `seed_match_arm_named_constant_takes_every_value_2026-12-25.sdn` (seed `match` on imported constants) already exist on `release/1.0.0`.
- **Four pointer helpers visibility parity:** kept private and baselined in frozen `src/os` (`scripts/check/private_import_baseline.txt`). Exporting them as `pub fn` is blocked by `push-primitive-api-added` (10 bare primitive findings), and adding `@allow(primitive_api)` churn across both repos just to shrink 4 baseline lines was declined.
- **Scratch worktree cleanup:** clean superseded worktrees `fx` (already merged in `#20346`, branch deleted) and `old` were removed; `bw` (modified local boot harness) was left untouched.

### Remaining items (genuinely gated on peer, external, or owner dependencies)

- **Peer `1609577` (`58ef0afdd37` and group I `27df63463d5` not yet merged on `release/1.0.0`):**
  - `native_generic_class_method_some_of_local_times_eight_2026-12-25` (build on `58ef0afdd37` once landed)
  - remaining cases of `native_generic_class_dict_get_float_or_record_2026-12-25` (records, direct `T` float/text returns, `u64`)
  - remaining cases of `native_result_of_another_record_through_field_list_arg_return_2026-12-25` (call argument, return, untyped `if` arm, untyped var, cross-module namesakes)
  - `native_generic_result_merge_leftovers_2026-12-24` cases (2) and (6)
  - `native_int_into_f64_enum_payload_refused_2026-12-24` (log repaired; code fix touches `method_calls_literals.spl` + HIR interpreter)
  - `work/rel100-array-lent-arg-20261224` (handed over to peer `1609577` after Stage 2 comparison)
- **Decisions 29 & 43 / Memory model M6:** held `work/rel100-record-bind2-20261224` and `native_returned_array_param_aliases_caller`.
- **Admitted compiler / cross-host CI:** Wave 3B `verification_pending` compiler rows (including `native_untyped_result_f32_tuple_payload_exits_97_2026-12-25`) await a newly admitted Phase 3 compiler containing the fixes; Wave 3C rows strictly await real cross-host/CI receipts.
- **SimpleOS boot verification & wiki:** `simple#20540` boot test with newly deployed seed; full desktop QEMU boot (wait for peer `1857306`'s post-`#20577` compositor theme-heap fix); wiki note on fd-table selection around a turn.
- **Owner approval (disk space):** deleting `$HOME/dev/shm-moved-20261224` (57 GB), `$HOME/.cache/simple-cargo` (26 GB), `$HOME/dev/p4clean-lane-20261201` (15 GB), `$HOME/dev/plans/handover_perf_followups_20261211/cargo-target-rel100-step2b` (127 GB).

## Session inventory

| Session | ID (lineage) | PID / tmux | Original plans | Stop reason & state |
| --- | --- | --- | --- | --- |
| **Session A** — Phase 3/4, SDK & Important (`P0`/`P1`) bugs | `b22a7166` (`bce79833` → `54d85ff1` → `58ae5080` → `a9fcb6d5` → `b22a7166`) | `130327` / `0:@0.%52` | `doc/03_plan/release/1.0.0/p3_p4_sdk_important_bugs_fix_plan_2026-12-23.md` (untracked in SDK worktree) | Exited after hitting weekly usage limit at `2026-12-25 20:13 KST` (review subagent `a321bc22ad3e4ef90` hit HTTP 429). One MIR fix branch ready for second-look review and PR. |
| **Session B** — SimpleOS / `release/1.0.0` handover & kernel/desktop | `ea6e3bf6` (`2bedf041` → ... → `9674fba3` → `ea6e3bf6`) | `3645127` / `0:@0.%47` | `doc/03_plan/release/1.0.0/merged_session_plan_2026-12-22.md`, `doc/03_plan/release/1.0.0/simpleos_qualification_handover_2026-12-22.md` | Exited idle at `2026-12-25 20:08 KST`, waiting for owner decision on two remaining optional-comparison (`== nil`) sites in `syscall_device_bar.spl`. Active PR worktrees already cleaned up. |

## Active worktrees and branches

### Session A (compiler / MIR / SDK)

| Worktree | Branch / HEAD | Clean? | Contents and status |
| --- | --- | --- | --- |
| `/tmp/claude-p3p4-next-20261223` | `work/rel100-generic-class-dict-float-20261225` @ `a5eb3af50cf` | Clean | 10 files (`+130/-4` vs merged parent `aefe8f80f2e`): decimal decode fix for generic class dict reads (`src/compiler/50.mir/_MirLowering/module_lowering.spl`, `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, `src/compiler/50.mir/mir_data.spl`), `compiler_mir` bumped to `2.109.0`, `test/01_unit/compiler/mir/generic_class_dict_get_float_native_spec.spl` (`7/7` pass, `3/7` pass without fix), `24/24` related MIR specs pass, `tierb.shs` PASS `131/131` at `a5eb3af50cf`, new row `native_generic_class_method_some_of_local_times_eight_2026-12-25.sdn`, updated `native_generic_class_dict_get_float_or_record_2026-12-25.sdn` (remains `open`). Needs second-look review, merge of latest `origin/release/1.0.0` (resolve `config/build/carbon_lib_packs.sdn` `compiler_mir` version), and PR. |
| `/tmp/claude-p3p4-base-20261223` | detached @ `a5eb3af50cf` | Clean | Comparison and local tier gate tree. |
| `/tmp/claude-p3p4-sdk-20261223` | `work/rel100-array-lent-arg-20261224` @ `a97c54e6908` | Untracked plan file | Commits `18e164ba728` and `a97c54e6908` (free a local array that a function only read). Handed over to Phase 3 peer (`1609577`) to land after its Stage 2 comparison. Also holds untracked master plan `doc/03_plan/release/1.0.0/p3_p4_sdk_important_bugs_fix_plan_2026-12-23.md`. |
| *(local branch)* | `work/rel100-record-bind2-20261224` (`9b7435db674` / `2ff6c31514f`) | Held | Record-element copy fix (`native_record_element_binding_shares`). Held on decision 29 (alias warning census) and decision 43 (copy rule). |

Note on the last `git diff` Session A saw before hitting its usage limit: `origin/release/1.0.0` had moved from `aefe8f80f2e` to `da36508315a` (`#20689`, `#20695`), so the 77-file diff against `origin/release/1.0.0` reflects upstream movement, not lost work on `work/rel100-generic-class-dict-float-20261225`.

### Session B (SimpleOS / kernel / desktop)

Active PR worktrees (`$T/s`, `$T/p`, `$T/b`) were already removed after `ormastes/simple#20622` and `ormastes/simple-os#294` merged. Only residual scratch worktrees remain under `/tmp/claude-1000/<shared-checkout-slug>/c8a1c397-80f5-49a6-85cc-9a3c0843a462/scratchpad/`:

| Subdir | Branch / HEAD | Clean? | Status |
| --- | --- | --- | --- |
| `fx` | `work/os-launch-whole-program-20261224` @ `274b41f9ff2` | Clean | Already merged via `ormastes/simple#20346` (`1cc82289458`); safe to remove. |
| `bw` | detached @ `a785e6fc3a0` | 9 modified files | Local boot-harness edits (`gui_entry_desktop.spl`, `make_os_disk_support.inc.c`, `syscall_process.spl`, `app_registry.spl`, 5 VFS files) used by `boot.sh` for `disk.img`. Verify `disk.img` reuse before removing. |
| `old` | detached @ `df04307608f` | Clean | Superseded baseline tree; safe to remove. |
| `so` | `simple-os` clone `work/os-launch-whole-program-20261224` @ `010029ba` | Clean | Superseded by `ormastes/simple-os` `main`; safe to remove. |

## Completed work summary

### Session A — merged PRs on `release/1.0.0`

- Earlier waves: `#19818`–`#20332` (native OOM stop, 32-bit boot widths, closure handles, `[u8]` layout/ops, narrow int truncation, optional/tuple/record/trait-object semantics, `W-RECORD-ALIAS`, baseline closure walk).
- Recent PRs: `#20411`, `#20412` (enum collisions), `#20414`, `#20437` (`stage3_hir_contract_model` Phase 3 probes), `#20449` (`return ()` bare return), `#20453` (compiled spec exit code), `#20458` (`x as bool` interpreter cast), `#20493` (approved `bootstrap-from-scratch.sh` hash), `#20498`, `#20538` (generic call in `if`/`match`/`??` arms), `#20548` (generic result payloads/named args/float/bool), `#20601` (untyped `Ok(4)` after `Ok(text)`).
- `#20647` (`40b324a30e4`, `compiler_mir` `2.105.0`): generic `dict.get` as `T?`, class unwrap, and five decode specs green again.
- `#20669` (`4afb9e056c6`, `compiler_mir` `2.108.0`): wrong record in a declared `Result` variable is refused at compile time (`131/131` local tier).

### Session B — merged PRs across `simple` and `simple-os`

- Earlier fixes: x86-64 port access, kernel overlay, launch memory leak, kernel-end cleanup, pointer-move leak, desktop launching programs, `make_os_disk.shs` spec fix, and `ormastes/simple#20346` (`1cc82289458`, whole-program launch from boot disk).
- `#209` port in `simple`: superseded by another session's PR `#20604` (`28a7585a4ba`), dropped cleanly without duplicating work.
- `ormastes/simple#20622` (`0c25ebac2f9`): direct-starter signal-right spec in `test/01_unit/os/kernel/ipc/syscall_signal_right_spec.spl`. Note: its GitHub check was cancelled without running because another session merged it concurrently; the spec passes `5/5` on the merged commit and passed local pre-push checks.
- `ormastes/simple-os#294` (`3d59b921575`): `.is_some()` fix in `kernel/ipc/syscall_device_bar.spl` when a program's device windows are released (now byte-identical with `simple`). Fable approved, GitHub CI green, and SimpleOS's own program-end boot test passes `119/119` (same results as unmodified `main`, so the fix is preventive).

## Unified priority queue (merged execution order)

### P0 — Immediate land / close-out

1. **Land Session A's `work/rel100-generic-class-dict-float-20261225`.** Finish the second-look review (after HTTP 429 resets or with an alternate reviewer), merge latest `origin/release/1.0.0`, resolve `config/build/carbon_lib_packs.sdn` to the next free `compiler_mir` version and reseal, rerun `build-carbon-libs.shs --check-versions` and local tier, open PR against `release/1.0.0`, and merge.
2. *(Pending owner decision — recommended)* **Session B: repair the two remaining optional-comparison (`== nil`) sites in `syscall_device_bar.spl`.** Verify behavior first, keep details out of public PRs until the fix is ready, and update `ormastes/simple-os` and `ormastes/simple` (`Allow-Frozen-Legacy-Update: simple-os`) together so the files remain byte-identical.

### P1 — Next compiler / MIR bugs (Session A)

3. **Fix `native_generic_class_method_some_of_local_times_eight_2026-12-25`.** Already probed on peer commit `58ef0afdd37` and still prints `"via 24 first 24 arg 40"`. Build on top of `58ef0afdd37` once the Phase 3 peer lands group I and `58ef0afdd37`.
4. **Complete remaining cases of `native_generic_class_dict_get_float_or_record_2026-12-25`.** After item 1 lands, cover records, direct `T` float/text returns, and `u64`. Coordinate with peer `1609577` before touching shared optional-in-dict code.
5. **Work next open MIR/tracking rows:**
   - `native_result_of_another_record_through_field_list_arg_return_2026-12-25` (P2)
   - cases (2) and (6) of `native_generic_result_merge_leftovers_2026-12-24`
   - `native_int_into_f64_enum_payload_refused_2026-12-24` (repair corrupted investigation log table)
   - `native_untyped_result_f32_tuple_payload_exits_97_2026-12-25`
   - close `generic_decode_count_specs_red_on_release_2026-12-24` with valid receipts.

### P2 — Next SimpleOS & cross-repo follow-ups (Session B)

6. **Release device mappings in non-x86_64 fault starters** (`arm32`, `arm64`, `riscv`, `x86_32`).
7. **Reconcile visibility of the four pointer functions** that are private in `simple` but `pub` in `simple-os`.
8. **Record remaining bugs:** missing `create_user_task_from_bytes_with_args_pid`; seed `match` on imported constants.
9. **Boot verification & docs:** boot-test `simple#20540` with a newly deployed seed; run a full desktop boot with the program-end cleanup (mind peer `1857306`'s theme-heap note for libraries at or after `#20577`); update the wiki line on selecting the fd table around a turn.

### P3 — Deferred / gate-dependent (both sessions)

10. **Unblock held `work/rel100-record-bind2-20261224`** once decision 29 (peer `1609577` alias-warning census) and decision 43 (peer `1857306` copy rule) settle. Keep `native_returned_array_param_aliases_caller` on hold under memory-model M6 until copy and release land together.
11. **Wave 3B/3C bug verification:** batch-verify `verification_pending` compiler rows once an admitted Phase 3 compiler contains the landed fixes; keep Wave 3C rows strictly awaiting real cross-host/CI receipts (never fabricate receipts).
12. **Clean up superseded scratch worktrees and owner-approved disk caches** (checking `bw`'s `disk.img` reuse first).

## Open owner decisions

1. **Session B:** Approve verifying and fixing the two remaining `== nil` optional-comparison sites in `syscall_device_bar.spl` across `ormastes/simple-os` and `ormastes/simple` together.
2. **Session A:** Approve deleting large unused directories to reclaim disk space:
   - `$HOME/dev/shm-moved-20261224` (57 GB)
   - `$HOME/.cache/simple-cargo` (26 GB)
   - `$HOME/dev/p4clean-lane-20261201` (15 GB)
   - `$HOME/dev/plans/handover_perf_followups_20261211/cargo-target-rel100-step2b` (127 GB, only if that handover is finished)
   - Keep `$HOME/dev/p4rel-lane-20261205` (28 GB), `$HOME/.cache/simple-rc78`, `$HOME/.cache/c21f`, and `/tmp/claude-1000/*`.

## Peer session coordination & non-overlap boundaries

- **Phase 3 / compiler peer (`1609577`):** owns group I (`expr_dispatch.spl`, `method_calls_literals.spl`), group J, commit `58ef0afdd37`, `native_generic_dict_get_optional_loses_value_2026-12-25`, landing `work/rel100-array-lent-arg-20261224` after Stage 2 comparison, decision 29 alias-warning counts, `a ?? b ?? d` over `f64`/`text`, and all `c21f` trees.
- **SimpleOS / desktop / seed peer (`1857306`):** owns `compositor/simple_web_window_renderer.spl` (theme heap repair after `#20577`), `KeptContentFrames.keep` / `drop_window` invariants (`test/03_system/os/desktop/kept_picture_copies.shs`), `apps/sshd`, `crypto/ssh_*`, `ed25519_ops`, `dual_backend`, `ssod_serve_signs_with_public_keys`, and the decision 43 copy-rule doc.
- **PR-landing peer (`2368206`):** owns value-copy / list-form changes and periodic PR queue landing.
- **Cross-host exclusions (PR `#19789`):** Linux `x86_64` bootstrap (`H1`), `phase-ladder*.yml`, `platform-wide-rc.yml`, `platform-wide-tools-rc.yml`, the 6 claimed O2 seed rows, and the 4 claimed driver/dispatch files (`driver_unit_order_index_v1.spl`, `driver_source_parse_streaming.spl`, `driver_build/native_file_worker_v1.spl`, unit dispatch in `src/app/cli/native_build_main.spl`).

## Mandatory guardrails & pre-push verification

- **Memory and process caps:** wrap every `simple`, `cargo`, `rustc`, `clang`, `lld`, and `qemu` call in `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 180 <cmd>`. Run at most 2 concurrent heavy jobs; require `MemAvailable >= 25 GiB` for QEMU/SimpleOS work and `>= 15 GiB` for MIR specs. Never write to `/dev/shm`. Do not run full compiler builds while peer Stage builds are active.
- **Worktree hygiene:** work only in disposable worktrees off `origin/release/1.0.0`; never modify tracked files in the shared main checkout; stage explicit paths (never `git add -A`).
- **Frozen sources & packs:** frozen `src/os` backports require `Allow-Frozen-Legacy-Update: simple-os` trailer. Whenever `src/compiler/` or `src/lib/` changes, run `sh scripts/build/build-carbon-libs.shs --check-versions --base <merge-base>` and bump/reseal `config/build/carbon_lib_packs.sdn` as needed. Keep strictly one `.csm` per `.sdn`.
- **Closure & landing integrity:** never fabricate receipts, weaken gates, or update protected hashes without explicit user approval. Do not include personal host paths or unfixed security details in public docs/PRs. Verify every PR with local gates, diff review, and non-failing checks before merging with `--match-head-commit`.
