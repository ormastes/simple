# P4 interpreter: two orchestrator specs reach 18 GB because of their import closure

- **Date:** 2026-12-03
- **Status:**
  - `caret_native_loopback_spec`: **fixed** on `release/1.0.0`. The spec's closure went from 838 modules to 172. The P4 child peaks at 4.6 GB in 1:53, down from more than 18 GB at the 900 s timeout.
  - `host_identity_v1_spec`: **fixed** on `work/orch-validation-reply-cleanup-split-20261203` (owner decision 2026-12-03, "Split cleanup out"). P4 closure 818 -> 186; the P4 child now loads in 1:27 at 5.0 GB, down from more than 18 GB at the 900 s timeout, then stops on two `final6` interpreter errors that are already fixed in source (#13657, #13468; see "Fix: host_identity_v1").
- **Area:** module layering in `src/app/orchestrator` and `src/lib/nogc_sync_mut/sosix`. P4's per-module interpreter footprint makes the layering cost visible.
- **Follows:** `p4_test_runner_rejects_green_spec_no_summary_2026-12-01.md` ("What did not shrink") and `p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`.

## Symptom

On P4 diagnostic `final6` (exe sha256 `ca27041c…7f84`), two orchestrator rows timed out at the runner's 900 s lane budget. Their spec children were still growing:

| Spec | Child VmHWM at timeout |
|---|---|
| `test/03_system/app/orchestrator/feature/caret_native_loopback_spec.spl` | 18.5 GB |
| `test/01_unit/app/orchestrator/host_identity_v1_spec.spl` | 18.1 GB |

The other orchestrator rows peaked at 4.7–6.5 GB. The QEMU Linux guest has an 8 GB cap.

## Cause: import closure, not the spec body

None of the candidate causes fit except closure size:

- **No quadratic loop or large fixture.** With its environment unset, the caret spec reaches `pending(...)` straight away. Its 900 s and 18 GB are all load time.
- **The host_identity body is cheap.** On the Rust seed (diagnostic, `bin/local/simple` sha256 `a02ac5abb6f2…`), the spec passes 27/27 in 31.5 s at 287 MB.
- **The closures are 4× larger.** P4 prints `[build] phase=source_closure … total=N`:

| Entry | P4 closure | Child peak |
|---|---|---|
| `tiny_spec` | 101 | 2.7 GB |
| `test_db_lane_main` | 288 | 6.4 GB |
| `caret_native_loopback_spec` (before) | **838** | >18 GB, still loading at 900 s |
| `host_identity_v1_spec` | **818** | >18 GB, still loading at 900 s |
| `caret_native_loopback_spec` (after) | **172** | 4.6 GB, 1:53 |

P4's interpreter cost is roughly linear in module count, at about 20 MB per module. That cost is TODO 510's per-closure footprint. These two specs simply have the largest closures among the orchestrator rows.

### Where the 800 modules come from

Import edges were walked statically from the `use` lines. The counter undercounts P4's total by about 40%, but it ranks edges correctly. Three hubs cause the size:

1. **`std.nogc_sync_mut.sosix.host` re-exported two custody types**, `HostHelperSettlementAckV1` (from `orchestration.host_helper_settlement_v1`) and `ContainerPrimaryAttachSessionV1` (from `container.terminal_session_v1`). They were added in `b51e0af1c0b` so that SMUX could import them through SOSIX. The settlement module alone reaches about 550 modules, which every `std.sosix.host` consumer then paid for. With the two lines in place the host facade's closure is 547 modules (counter). Without them it is 118.
2. **`caret_session_protocol_v1` imports `server_command_v1`** (772 modules, counter) for `server_selection_v1`. It also imports `validation.OrchestratorValidationReplyV1`. The caret spec used only the two pure SDN field helpers from this module.
3. **`app.orchestrator.validation.OrchestratorValidationReplyV1`** carries process-local cleanup owners as optional fields. Three of them are each the root of a ~600–750 module subtree: `HostServiceCleanupV3`, `SmuxRuntimeServerTurnV5` and `ControllerDispatchOwnerV3`. Every module that builds this reply loads all of them.

## Fix (caret_native_loopback)

- `src/lib/nogc_sync_mut/sosix/host_custody.spl` (new) re-exports the two custody types. `std.sosix.host` no longer does. `src/os/apps/smux/api.spl`, their only importer through SOSIX, now imports `std.nogc_sync_mut.sosix.host_custody`. That path is still a SOSIX import, so `smux_sosix_boundary_spec` admits it.
- `src/app/orchestrator/caret_session_codec_v1.spl` (new) is a leaf for the pure field codec: `orchestrator_caret_parse_dict_v1`, `_str_v1`, `_int_v1`, `_bool_v1` and `_arr_v1`. It imports only `std.common.sdn`. `caret_session_protocol_v1` re-exports all five with `pub use`, so its callers do not change. The function bodies moved unchanged.
- `caret_native_loopback_spec` imports the two helpers it uses from the codec.

Closure counter, before → after:

| Entry | Before | After |
|---|---|---|
| `std.nogc_sync_mut.sosix.host` | 547 | 118 |
| `caret_native_loopback_spec` | 808 | 144 |

Other specs that shrink from the host-facade cut alone, out of 137 orchestrator, CI and container specs: 43. Examples:

| Spec | Before | After |
|---|---|---|
| `host_authenticated_route_v6_spec` | 586 | 173 |
| `windows_docker_*_spec` (×4) | 569 | ~182 |
| `container_exec_*_v3_spec` | 557 | 517 |

## Measurements

P4 measurements used a byte copy of `final6` `rel/` (exe sha256 `ca27041c…7f84`), run as `run <spec>` with `SIMPLE_MCDC_MODE=on` under `systemd-run --user --scope -p MemoryMax=20G -p MemorySwapMax=0`. The worktree was a fresh `release/1.0.0` (`d368380e638`) with its SCV seeded by a Stage 2 `native-build` of `hello_world.spl`. Peaks come from `/usr/bin/time` and from VmHWM sampled every 2 s.

| Run | Closure | Peak | Wall | End |
|---|---|---|---|---|
| caret, before (lane record, `test`) | — | 18.5 GB | 900 s timeout | timeout |
| caret, before (`run`, stopped at 150 s) | 838 | 13.4 GB at 150 s, still rising | — | killed |
| caret, after (`run`) | 172 | **4.60 GB** | **1:53** | see note below |

**Note on "after":** the peak is up to an interpreter error. The run stops in the example with `field access on non-struct value`. The trace ends at `NamedVar AssuranceStrictness` → `NamedVar fallback`. That is the `policy_schema.from_name` P4 lowering defect already diagnosed in `p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`. It is fixed in source but needs a P4 rebuild. With the environment unset, the rest of the example is a `pending` call, so no further load is expected after the error.

Seed regression runs (diagnostic `bin/local/simple` copy):
- `caret_session_protocol_v1_spec`: 3/3. That includes a new example that calls all five helpers through the protocol module's re-export and through the leaf. The seed resolves even a non-`pub` `use`, so on the seed that example is not red without `pub`. It guards the self-hosted resolver.
- **P4 probe of the re-export.** An untracked three-file probe (leaf → multi-line brace `pub use leaf.{a, b}` → consumer) on the `final6` copy prints `a=42 b=x! c=2` (1.8 GB, 45 s). A plain-`use` variant also resolves on P4, so plain `use` makes no negative control there either. Multi-line brace `pub use` is already relied on in `80.driver/driver_aot_output.spl` and `driver_api_core.spl`.
- `smux_session_messaging_spec`: 13/13, and `smux_client_context_spec`: 3/3. Base gives the same results.
- `caret_native_loopback_spec` and `caret_orchestrator_container_agy_acceptance_spec` are blocked by environment, as on base.
- `smux_sosix_boundary_spec` is 2/3 on both base and branch. The failing example is the existing direct `std.nogc_async_mut.container` and `std.nogc_sync_mut.orchestration` imports at `api.spl:63,67`, which this change does not touch.

## Fix: host_identity_v1

### Before

`host_identity_command_v1` returned `OrchestratorValidationReplyV1` and set its `host_identity_cleanup` field. The spec's closure (818) therefore ran through `validation.spl`. Counter, with the host-facade cut already applied:

| Validation edges kept | host_identity closure |
|---|---|
| all | 774 |
| none of the 8 owner-type edges | 168 |
| only `host_service_domain_v3` | 640 |
| only `runtime_connection_recovery_v5` | 745 |
| only `controller_dispatch_owner_v3` | 636 |

Moving those three owner types into leaf modules was not a small change:
- `HostServiceCleanupV3` has variants holding `HostLinuxServiceCurrentV4` (about 600 modules).
- `SmuxRuntimeServerTurnV5` holds the v5 connection owner and the domain.
- `ControllerDispatchOwnerV3` is a class whose methods use dispatch internals.

### Change

Owner decision 2026-12-03: "Split cleanup out".

- `OrchestratorValidationReplyV1` (`validation.spl`) now holds only `exit_code` and `output`. It imports no owner module.
- `OrchestratorOwnedReplyV1` (new, `owned_reply_v1.spl`) is the old struct's flat shape: `exit_code`, `output` and the 13 owner fields. It is returned by every writer that can retain an owner, by `orchestrator_command_v1`, by `orchestrator_reply_cleanup_v2` (body unchanged, so cleanup order and error text are unchanged), by the gateway dispatch, and by the caret readers. Because it stays flat, every `.exit_code` and `.output` reader is unchanged.
- Light commands still return the validation reply. The dispatcher lifts them with `orchestrator_owned_reply_v1`. They hold no owner, so nothing can be dropped.
- The host identity family (`host_identity_command_v1`, `host_identity_profile_v1`) returns `HostIdentityReplyV1` from the leaf `host_identity_reply_v1.spl`. It holds `exit_code`, `output` and `host_identity_cleanup`. The heavy callers (`controller_authority_issue_v1`, `host_identity_exchange_v1`, `command.spl`) lift it with `orchestrator_owned_host_identity_reply_v1`.
- `test/01_unit/app/orchestrator/validation_reply_closure_v1_spec.spl` pins this. It checks the reply's fields and that no owner module is imported by `validation.spl` or by the three modules `host_identity_v1_spec` imports. It fails on base `322990d3257` (0/3) and passes after the change (3/3). `owned_reply_v1_spec` (4/4) covers the lift and the dispatcher.

### Results

Static counter (`use` lines; it undercounts P4 but ranks correctly), base `322990d3257`:

| Spec | Before | After |
|---|---|---|
| `host_identity_v1_spec` | 753 | 153 |
| `host_identity_profile_v1_spec`, `_template_v2_spec`, `wa_src_lane6_profile_reexport_spec` | 759 | 161 |
| `container_plan_prepare_v1_spec` | 755 | 514 |
| other specs that reach the owned reply | — | +1 or +2 each (the new `owned_reply_v1` and `host_identity_reply_v1` modules) |

P4 `final6` byte copy (exe sha256 `ca27041c…`), `run host_identity_v1_spec`, 16 GB scope, worktree SCV seeded by a Stage 2 `native-build` of `hello_world.spl`:

| Run | P4 closure | Peak | Wall |
|---|---|---|---|
| before (lane record) | 818 | >18 GB | 900 s timeout |
| after | **186** | **5.0 GB** | **1:27** |

The closure and load memory are fixed, but the spec is **not yet green on `final6`**. The 5.0 GB is the load-phase peak. On the seed the same spec passes 27/27. Both `final6` errors are explained by interpreter fixes that landed after `final6` was built (2026-12-01 20:56); see "P4 errors after the split (traced 2026-12-03)" in `p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`:
- `invalid operands for <=` (before the first `describe`): the module constant `identity_linux_pid_v1: i32 = getpid()` in `host_identity_store_linux_v1` called `io_runtime.getpid`, whose `rt_getpid()` had no arm in `final6` (bound by #13657), so `pid <= 0` compared nil. With that one constant set to a literal, `final6` runs the real spec into its first example.
- `unresolved method call: is_ok (receiver kind result)`: `final6` has no `Value.Result` method arm (added by #13468). A three-line probe with no orchestrator import reproduces it. The earlier probe did run its first example; it stopped inside it at `24:28`, not before it.

Seed (diagnostic `bin/local/simple` copy), 37 specs that import the reply, its writers or `reply_cleanup_v2`. Pass counts are identical before and after:
- Green on both: 32. Examples: `host_identity_v1` 27/27, `controller_gateway_v1` 36/36, `controller_authority_issue_v1` 12/12, `host_identity_exchange_v1` 17/17, `server_contexts` 4/4, `controller_workload_store_owned_v2` 6/6.
- Pre-existing failures, the same on both: `wa_src_lane6_profile_reexport` 0/1 and `host_linux_service_remote_build_v4_open_authority` 5/6.
- Blocked by environment on both: `caret_native_loopback`, `caret_orchestrator_container_agy_acceptance`, `controller_host_route_v3`, `host_linux_provision_startup_v3` and `enrolled_host_signed_fixture` (9 passed, 5 blocked).
- `remote_run_drive_v1` hits the 900 s timeout on both. It ran 0 examples on either side. As a substitute check, all 103 `contains`/`index_of` source literals it asserts against `remote_run_command_v1`, `remote_run_abandon_v1` and `remote_run_v1` occur the same number of times before and after.
- `controller_host_route_v3` is blocked on both sides, so the type edit in it is not covered by a seed run.
- Seed RSS is not used as evidence. It is bimodal, about 0.3 GB or 0.8 GB, and it swings both ways on specs whose closure did not change.
- `seed-simple check` cannot audit the types. A negative-control file that reads `.journal_cleanup` from a validation reply stops at `unresolved type: OrchestratorValidationReplyV1`, because `check` does not resolve cross-module types. Every owner-field read was classified by hand instead: no light-typed receiver remains.

The general lever is still TODO 510: per-module interpreter cost (P4 build quality, the SCV decode passes) or lazy module loading.
