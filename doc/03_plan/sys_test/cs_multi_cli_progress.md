# Caret Suite multi-CLI progress verification

Release baseline `3fd5d617e25dcb18b03c34ebb800c2c159cbeff4`, Linux aarch64, 2026-12-20.

| Check | Acceptance evidence | Current result |
|---|---|---|
| Provider preflight | Each installed CLI answers the same bounded arithmetic prompt | Codex, Kimi and agy returned 14133. Claude reported its weekly quota limit. |
| Single-provider dashboard | For each CLI, cs_live_agents_system_spec launches a pane, sends input, observes the computed answer in the right half of the dashboard and closes the pane | Unexecuted |
| Concurrent sessions | Launch at least two providers concurrently, switch selection, send distinct prompts, attribute output and approval events to the correct pane, stop one and observe the other continuing | Unverified |
| Approval and exit | cs_monitor_hook_progress_spec feeds a permission hook between output and exit, and checks active, waiting_approval and exited | Regression added, unexecuted |
| UI controls | Run cs_command_sweep_system_spec, cs_keybindings_pty_spec, cs_launch_dialogs_pty_spec and cs_tui_gui_agent_interaction_system_spec, including slow examples | Seven examples unexecuted |
| Live progress | Capture an intermediate dashboard frame and final status for each provider, including a silent child, and ensure stale events do not cross session generations | Unverified |

The host's installed compiler identifies itself as the Rust bootstrap seed. The latest ARM64 release candidate archive found (rc.74) declares PHASE 3. Resume system verification with a qualified full-CLI runtime and retain per-example results, including pending cases. The direct CLI preflight does not exercise the dashboard.

## Execution outcome, 2026-12-21

The rc.74 ARM64 producer compiled and linked the bootstrap hello program. During the Phase 4 debug CLI build, worker 2 of 3 exited with status 1 on both attempts and sealed zero results. The compiler reported 230 failed modules and blocked linking. The six-spec batch stopped at its executable precondition. Executed dashboard examples: 0. Both monitor regressions, including peer and replacement-process isolation, remain unverified.

The release CI seal-fixture self-test passed after repair. Six other repository checks failed on the same head. The canonical Caret CI stopped during SDK discovery. Neither workflow supplied dashboard execution evidence.

The failed Phase 4 compilation reported two specific lowering errors. Release commit `6c791d0b176` corrected the nonexistent filesystem-event index. An isolated ARM64 bootstrap compilation reproduced the unresolved `tree_kib` binding in the worker receipt helper. Explicitly initialized counters and guarded assignments produced the expected 3 KiB result in that reproducer. The failing expression form involved consecutive conditional value bindings before a tuple return. The bootstrap compiler still needs coverage for this lowering case.

The rebuild at `8c97fb5c059` stopped at a different diagnostic. The rc.74 ARM64 producer reported a HIR cache publication failure for `src/compiler/55.borrow/borrow_check/lifetime.spl`. Other workers subsequently reported a blocked ledger. The producer omitted the operating-system error, and the cache key existed after termination. The cause of the failed write is undetermined. Phase 4 exited 1 before linking, so none of the seven queued dashboard and PTY specs executed. The release source includes cache-publication retry handling and a focused regression in `test/01_unit/compiler/driver/hir_cache_store_publish_retry_spec.spl`; this compiler change requires a producer built from that source to exercise it during bootstrap.

The source bootstrap subsequently produced an admitted Linux ARM64 Stage 2 compiler. Its executable SHA-256 matched the admission receipt (`266d0f3ea01299c93d45b308b7a4d638ae7f74cbd6d601a96e8db73338405998`). During the separate compiler verification suite, the process-tree watchdog recorded `status=rss-cap-exceeded`, exit 88, a 7,800,000 KiB limit and a 7,851,888 KiB peak. The dependent job stopped before Phase 3. No dashboard or PTY example executed. The inspected Linux x86-64 CI artifact (17401775973) contained diagnostics only.
