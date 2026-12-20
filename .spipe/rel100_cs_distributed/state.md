# Lane state — rel100_cs_distributed

**VERIFICATION BLOCKED** — Start from `release/1.0.0` at `10c8029b1042b09ab07a81a803a321cf329d0f51`. Control distributed CLI workers from one Caret Suite session through Simple Orchestrator and Simple Container, and account for temporary files on exit. The operator guide covers the SCV Git gateway separately for repository exchange. CS and Orchestrator handle worker execution.

## Acceptance criteria

Requirement IDs follow `doc/02_requirements/feature/{cs_caret_suite,caret_distributed_orchestrator}.md` and the DevHub integration spec. Paths below are verification targets. No release acceptance has been recorded.

| AC | State | Evidence needed |
|---|---|---|
| FR-2, CARET-01/02 | Pending | Launch Claude, Codex, agy and Kimi with real CLIs. Capture each reply in `test/03_system/app/llm_caret/cs_live_agents_system_spec.spl` or a companion scenario. |
| FR-3/4, MUX-01/02 | Pending | Exercise input and monitoring in terminal and native GUI via `test/03_system/app/llm_caret/cs_tui_gui_agent_interaction_system_spec.spl`. Demonstrate phone SSH reconnect to the same session per `doc/07_guide/app/llm/cs_distributed_workers.md`. |
| ORCH-01..03, RUN-01/02 | Blocked | Confirm distinct worker placement and remote response via `test/03_system/app/llm_caret/cs_orchestrator_second_worker_live_spec.spl`. |
| CTR-01..03 | Blocked | Verify owned attempt cleanup, unrelated sentinel survival, crash preservation and final reap in `test/03_system/app/orchestrator/feature/{caret_close_receipt_v1,caret_orchestrator_container_agy_linux_acceptance}_spec.spl`. |
| SCV gateway and DevHub P4 | Blocked | Verify draft round trip and composed orchestration in `test/02_integration/app/dev_server/devhub_scv_orch_files_mail_integration_spec.spl` (suite covers REQ-SDS-001 and REQ-SDS-006..012). |

## Diagnostics only

Rust bootstrap seed on rootless Podman 4.9.3 executed 7/7 cleanup unit cases and 1/1 live sentinel case. Local logs are `/tmp/astracleanup.xhR5HAHO/{unit,live}` with inventories `before` and `after`. SCV draft loopback executed 6/6 on the seed. Composed DevHub P4 stopped at `authority_v1.spl:85` before assertions. Extracting the baseline identity case reproduced the same authority failure. The isolated SCV replay case passed. Independent gateway service and protocol specs each terminated with a segmentation fault. These runs cannot qualify the release.

A separate P4 native runner invocation reported 3/3 close receipt cases passing with exit 0. Standalone SMF compilation failed with `missing_module_surface_for_std.nogc_sync_mut.io.env_ops`, so execution fell back to the interpreter without MC/DC evidence. See `/tmp/astra-receipt-native.log`.

The cached P4 GUI suite exposed a SPipe wrapper bug. `spipe_rewrite_method_expect_line` includes a trailing parenthesized comment in the assertion rewrite, leaving a stray `)` before the comment. The generated witness is `/tmp/astra-ui.E1IsyT/wrapper.spl:344`. The author is moving the comment onto a separate line. Verification of that change and a general rewriter fix remain open.

## Work in progress

- The ARM P3a → P4 build timed out at P3a (exit 124) on pinned revision `4ef0a210a3899b0979702c55621524e3af3471cb`. Build logs are in `/tmp/astra-runtime.eKtl`. Upstream commit `90ba7d233330` fixed MIR after that revision. No runtime has been admitted.
- The GUI and shared writer paths now reject cross-session writes and stale snapshots when identity or epoch checks fail, requiring reattachment where needed. Bounded read-only follow is authored. Evidence is limited to source and static checks because P4 HIR blocks execution.
- The live matrix and manual now cover Claude, Codex, Kimi and agy with a separate secure temporary directory per row. Live execution is pending.
- Worker close handling is in progress. Bind the launch UID, plan digest and generation to the worker instance, pane and session. Reject uncertain or stale ownership and exercise identical IDs on two workers across restart while preserving the sibling.

## Open issues

- **Prior P1** — Worker close routing in `src/app/orchestrator/caret_session_service_v1.spl:730–738` can release a reservation or allow a retry when the reply has malformed or missing `code` or `ok` fields. Require explicit, correctly typed values consistent with the status before either transition. Keep uncertain outcomes reserved.
- Rootless Podman retains crashed session state. Automatic relaunch is unavailable.
- The user has been asked for live host and SCV staging aliases. Live qualification remains pending.

## Review and verification

The timeout prevented qualification from running. The installed watcher `/tmp/astra-runtime.eKtl/qualification-watcher.sh` waits for the exact build monitor to exit. It requires exit code 0, a P4 PASS, and matching frozen SHA and input digest before invoking `/tmp/astrasystem.o1GAbmmg/qualify.py` once without external or live credential flags. See `/tmp/astra-runtime.eKtl/qualification-watcher.log`.

Numbered-artifact, environment guard and whitespace checks passed on the pre-rebase tracked changes.

The typed reply decoder now addresses the prior P1 in source. Its executable malformed-reply tests remain unrun. Worker verification reached the six-cycle cap. The registry spec terminated with SIGSEGV. Degraded runs reported 2/2 ownership and 3/3 receipt cases passing. Neither qualifies the worker route. The source patch, tests and guide remain local. The close receipt SPipe spec crashed on the hand-linked P4 runtime. The gated Linux live acceptance spec did not run.

The RC deployment script drops the current environment token. No stored GitHub CLI authentication was available, so deployment was blocked. Verification remains blocked. Landing is pending.

## Landing request

The user requested an admin merge into `release/1.0.0` after Astra reviews the final diff. Astra inspected the typed reply repair. The GUI rebase preserves upstream roster scrolling and remote selection guards. The requested merge does not establish runtime qualification.

## Remaining verification

Restore RC deployment access, resolve the runtime failures and verify on the deployed self-hosted Simple runtime. Record revision, environment, executed counts and durable evidence for each row. Keep missing fixtures and skipped scenarios open. Update manuals from admitted specs and run repository verification.
