# Held rows without a recorded blocker, 2026-12-24

Lane vpclean-l2, linux_aarch64, release `4741e5d4982`. Tracking data only. No build and no Simple
spec was run. 16 held rows had their condition only in text. 12 stay held and 4 are open again; each
has one blocker. None could be closed.

| Row | Decision | Blocker | Missing |
|---|---|---|---|
| `draw_ir_8k_native_evidence_blocked_2026-08-12` | held | `blk_vpl2_drawir_stage4_specs` | Stage 4: three specs |
| `native_build_cold_init_admission_wall_386s_2026-11-07` | held | `blk_vpl2_cold_init_idle_wall` | idle host; the Stage 2 exists |
| `native_theme_package_aggregate_return_nil_2026-07-24` | held | `blk_vpl2_theme_stage3_native` | Stage 3 |
| `llm_strict_host_completion_blockers_2026-06-29` | held | `blk_vpl2_llm_strict_host` | host with five live resources |
| `pure_hosted_tui_missing_runtime_abi_2026-12-13` | held | `blk_vpl2_pure_tui_full_smoke` | one heavy smoke run; the Stage 2 exists |
| `robust_lint_lane_scan_latency_2026-08-21` | open | `blk_vpl2_lint_dir_stage4_latency` | code: phase timings, latency and RSS gate for a directory |
| `simple_ring_async_base_open_evidence_2026-08-26` | open | `blk_vpl2_await_poll_lowering` | code: await lowering, static placement proof |
| `spkc_p3_authority_publication_atomic_journal_nonadmission_2026-08-26` | held | `blk_vpl2_spkc_close_form` | decision on scope `stage3` |
| `starfive_dtb_policy_rv64_object_link_2026-08-20` | held | `blk_vpl2_starfive_board` | StarFive board |
| `web_showcase_4k_frame_time_unbudgeted_2026-09-13` | held | `blk_vpl2_showcase_4k_budget` | owner budget, then Stage 4 on Vulkan |
| `deployed_simple_runtime_missing_blocks_mcdc_rt_hal_2026-08-25` | held | `blk_vpl2_mcdc_stage4_check` | Stage 4 |
| `release_stage1_native_build_worker_sigsegv_2026_10_20` | open | `blk_vpl2_release_yml_stage1_runner` | code: cause and fix of the Linux signal 11; then a release.yml run |
| `stage3_phase2_surface_stall_after_huffman_46gb_2026-09-14` | held | `blk_vpl2_stage3_surface_full_run` | full Stage 3 run |
| `stage4_deploy_timeout_blocks_release_path_guard_2026-07-08` | held | `blk_vpl2_stage4_deploy_probe` | Stage 4 deploy on Linux x86_64 |
| `windows_scv_inventory_cold_init_memory_2026-11-07` | held | `blk_vpl2_win_stage3_cold_init` | Windows Stage 3 |
| `bootstrap_portability_stale_owner_contracts_2026_10_12` | open | `blk_vpl2_portability_windows_freebsd` | code: the regression test on Windows paths; then Windows and FreeBSD runs |

**What was run**

- SPKC: `node --test` with Node 22.24, the four files named in the record: 10/10, 4/4, 4/4, 10/10.
- LLM: `check-llm-strict-host-prereq-doctor.shs`: `blocked_gate_count=5`.
- MC/DC: seed 457c6e4a4ba5 `check src/lib/common/mcdc/model.spl`: exit 0. The seed does not count.
- release.yml: read the logs of run 42459788913 (2026-11-08, `c4a6c6ac91f`), last read today with
  `gh api repos/ormastes/simple/actions/jobs/<job>/logs`. Linux job 128681631164: 508159 bytes, sha256
  `7d0ff449fbf6da0f8e2bae997933884663434ac8cb32f343834d2e5ecced8110`. Lines 3075 and 3084: the two MCP
  builds were refused for memory. Line 3090: the test runner build was refused because parse sharding
  was off; the step had set that itself (line 2962), and release.yml no longer does. No signal 11. The
  seed built the runner. The job failed at step 30, "Smoke packaged simple and test runner": the
  packaged simple has no `run` command. Windows job 128681631249 failed at step 18, "Install LLVM", 504.
- Cold init was not repeated: the host had load 59 on 14 cores.

**Why the ring row is open.** Its record requires that await is lowered to the poll ABI.
`desugar_await_expr` in `desugar_async.spl` still emits `block_on`. `mission_adapter.spl` sets
`link_time_static_proven` and `allocation_free_proven` to false. This is code that is not written.

**Why the lint row is open.** Its required fix has four parts. The manifest cache and the file chunks
are in the source. Phase timings and a latency and RSS gate for a directory are not written. The report
gives no limit for that gate; the 120 s in it is only when the first scan was stopped.

**Why the release row is open.** No cause and no fix is recorded for the Linux signal 11, and the
workaround is still at `release.yml:1029`. The memory refusal is another cause and has its own row,
`native_build_default_worker_budget_26gib_refuses_pool_at_49gb_free_2026-11-09`.

**A second spec as a condition.** The question for each row: does its own report ask for it?

- SPKC: no. It asks for nine Node cases and a review; both exist. Held for the scope decision. The
  general close gate will still ask for two `_spec.spl` paths, and none covers this code.
- Stage 3 surface: no, and two specs exist. Held for the full run.
- Portability: no. But its regression test still gives the MSYS path of `pwd` to Python and stopped
  on Windows with FileNotFoundError. That is not fixed on release, so the row is open.

**Policy code.** Same method as `vpclean_l4h_policy_2026-12-24.md`, seed 457c6e4a4ba5, all 16 rows.

| Row | Before | After | Change |
|---|---|---|---|
| draw_ir | allowed_route_complete | verification_pending | blocker only. The Stage 4 passes are of 2026-12-16; the CLI sources and two of the specs changed since |
| cold init | refused_wrong_route | verification_pending | group `source_specs` (seed, interpreter); new criterion `crit_cold_init_wall` |
| theme package | refused_wrong_route: no selector matches | refused_wrong_route: expected `stage3`, got `stage2` | route conditions written as groups; what remains is the missing Stage 3 |
| windows cold init | verification_pending | verification_pending | blocker only |
| other 12 | refused_missing_evidence | refused_missing_evidence | they have no acceptance criteria, so the policy stops there |

For these 12, a throwaway criterion was added in a scratch copy. All 12 then gave
verification_pending and named the blocker, so their component is valid and the group that was
probed can be met. A close still has to add real criteria. For the portability row only the group `linux`
was probed; the scope had three systems in one group and is now one group for each system, with
`windows` added. No receipt was changed.
