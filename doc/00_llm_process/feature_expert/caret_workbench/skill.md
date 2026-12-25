# Feature Expert — caret_workbench

Caret as a profile of the shared Simple IDE workbench, with smux as the IDE's
general terminal service. Read this before touching `src/app/llm_caret/`,
`src/app/ide/`, or `src/os/apps/smux/` — several of the landmines below cost a
session hours each and are not discoverable from the source.

## Role

Own the process knowledge for making Caret's TUI/GUI, the IDE's terminal
service, and the local-model lane one working product rather than three
independent dashboards.

## Pipeline Links

- [research](../../skill_command/skills/pipe/research/skill.md)
- [design](../../skill_command/skills/pipe/design/skill.md)
- [impl](../../skill_command/skills/pipe/impl/skill.md)
- [verify](../../skill_command/skills/pipe/verify/skill.md)
- [pipeline next step plan](../../pipeline_next_step_plan.md)

## Feature Links

- Research (design of record):
  [`doc/01_research/app/llm_caret/caret_suite_ide_workbench_smux_migration_2026-09-05.md`](../../../01_research/app/llm_caret/caret_suite_ide_workbench_smux_migration_2026-09-05.md)
  — **source review only; nothing in it was executed.** Its defect IDs
  (CARET-H001/H002, MUX-H001..H006, GUI-H001/H002) are the shared vocabulary.
- Lane state: `.spipe/caret_workbench/state.md`
- Slang local-inference record:
  [`doc/08_tracking/bug/caret_slang_local_inference_provider_missing_2026-08-21.md`](../../../08_tracking/bug/caret_slang_local_inference_provider_missing_2026-08-21.md)
- Source: `src/app/llm_caret/`, `src/app/ide/`, `src/app/editor/`,
  `src/os/apps/smux/`, `src/lib/gc_async_mut/slang/`

## The shared contract — import it, do not re-derive it

`src/app/llm_caret/workbench/session_contract.spl` is the single session type
surface for the TUI, the GUI, the IDE terminal service, and the Caret lifecycle
adapter. It exists so those lanes cannot each invent a session notion and then
disagree at the seam.

Two rules it encodes:

1. **Identity is `(value, generation)`** — never a row index, a bare PID, or a
   display name. A restarted agent keeps its id and bumps its generation, so a
   message captured against the old generation is REFUSED rather than landing in
   the replacement. `same_session` requires both halves.
2. **The four state axes are independent**: `ProcessLifecycle`, `AgentTurn`,
   `Transport`, `CapabilityEvidence`. A live process is not a working agent; a
   dropped transport is not an exited child; a declared capability is not a
   verified one. Collapsing them is exactly how a UI reports `Connected` over a
   session that never handshook (GUI-H001).

`ComposerDraft` binds its target at capture time — switching the selected agent
must not redirect an in-flight draft. `draft_targets(draft, live)` is the check.

Probe-verified on the Sep-5 seed (`build/nb/fixtures/probe_contract.spl`):
`same_after_restart=false`, `stale_draft_targets_new_gen=false`,
`draft_targets_own=true`.

## Host landmines (measured 2026-09-05, this mac)

- `bin/simple` is a **bootstrap Rust seed**. It has no `run`/`test`. The working
  runner is `src/compiler_rust/target/bootstrap/simple run <file.spl>`.
  `bin/simple test` is LOAD-ONLY here.
- **Module resolution is file-relative.** A probe in `/tmp` fails with
  `module path segment 'app' not found` even though the module is fine. Put
  fixtures in `build/nb/fixtures/`.
- The `run` verdict grammar is `N examples, M failures` — **not** `Results:`,
  which is the `test` grammar. The runner emits the singular `1 failure`, so
  match substrings.
- **PTY is NOT usable — do not plan a terminal on it.** An early read of this
  tree concluded "the externs are backed, so smux gets real terminals under the
  seed". That was WRONG and it was corrected by measurement on 2026-09-05.
  Three independent problems:
  1. Only `rt_pty_open` and `rt_pty_spawn` are registered in the interpreter
     extern table (`interpreter_extern/mod.rs:2803-2804`). `rt_pty_read` and
     `rt_pty_write` are registered nowhere, so they resolve to
     `E-SFFI-001 unknown extern function` and silently return nil.
  2. `rt_pty_spawn` returns `-1` on this host even with two fresh fds.
  3. The declarations in `smux_remote.spl:22-30` DISAGREE with the definitions
     in `pty.rs`: fd is `i32` vs `i64`, and the second parameter is `buf_size`
     vs `timeout_ms`. So even once registered, the calls are wrong.

  What actually works, and what smux now uses: **real child processes over
  pipes**, via `std.nogc_sync_mut.io.process_ops` (no raw `rt_*`). That
  satisfies a real-child nonce oracle. It gives no controlling terminal, so
  job control and full-screen TUI passthrough remain out of reach.
  Record: `doc/08_tracking/bug/pty_externs_unusable_under_seed_interpreter_2026-09-05.md`.
- **A module-level `var` write is silently discarded when the RHS method reads
  `me`.** `_svc = _svc.add_session(...)` loses the write. Workaround:
  `val cur = _svc; _svc = cur.add_session(...)`. This had already left
  `smux_api_spec` 4-of-5 RED before any workbench change. Tracked RED spec:
  `test/01_unit/compiler/module_var_write_lost_when_rhs_reads_me_spec.spl`.
- An extern with no runtime backing **silently returns nil** in this repo.
  Verify backing before trusting any new `rt_*` result.
- **Never `git stash` in this working copy.** It is shared with peer sessions and
  the stash stack is global. Measured 2026-09-05: a lane's `git stash` failed to
  create (blocked by a conflicting untracked entry), and its `git stash pop` then
  tried to apply an unrelated stash belonging to ANOTHER session. It aborted with
  "stash entry kept" and nothing was lost — but only because the conflict check
  caught it. Use a copy, not the stash stack.
- **`var row = outer[1]` on a nested array copies**, and writes through the
  binding are silently discarded. Chained `outer[0][1] = x` and top-level
  `flat[1] = x` both work. See
  `doc/08_tracking/bug/nested_array_element_bound_to_var_copies_2026-09-05.md`;
  the workbench TUI grid uses a flat row-major `cells: [text]` because of it.

- **Inexplicable "symbol not found" / orphaned helper: diff against
  `git show e274cd33719^:<file>` before anything else.** That merge commit
  clobbered spec preambles and live code across lanes (llm_caret 138/157 ->
  157/157 once restored, `2796fe9a93c`). Full note:
  [llm_caret_messaging](../llm_caret_messaging/skill.md) § Landmines.

## slang local model on macOS

The local path is GGUF through ggml
(`src/runtime/slang_ggml_shim.c`, int64-only ABI, dynamic SFFI, behind
`model_executor/backend.spl`). It generated real text on a DGX Spark on
2026-09-04. On macOS:

- `scripts/check/build-slang-ggml-shim.shs` is **Linux-only** as written: it
  defaults `LLAMA_ROOT=/home/yoon/dev/llama.cpp` and hard-requires
  `build/bin/libllama.so`. macOS builds `libllama.dylib` (confirmed — the
  llama.cpp build here produced `libggml-*.dylib` plus a Metal backend).
- Model discovery walks **directories**: `scan_model_root` /`describe_model` in
  `model_executor/model_loader/native_formats.spl`. Layout is
  `<SLANG_MODEL_ROOT>/<model-name>/<file>.gguf`, not a bare file in the root.
- `curl`/`wget` are blocked by a project hook. Model bytes come via `git lfs`.
- **Acceptance is generated tokens through `caret --provider slang_local`**, read
  from the last stdout line of
  `scripts/check/check-slang-ggml-inference.shs`. A load, a `--version`, or
  "the model was found" is not evidence.

## Windows: smux panes, split dashboard, live agents (2026-10-03)

- **Run on phase 1 from current source.** Build the seed driver into a private
  target dir (`cargo build --profile bootstrap -p simple-driver`, MSVC env
  sourced, no `llvm` feature so no `LLVM-C.dll`); the deployed seeds predate
  the fixes below. A seed linked against LLVM dies silently with
  0xC0000139 unless the matching `LLVM-C.dll` is on PATH.
- **smux real-child API** lives in `src/os/apps/smux/api.spl`
  (`smux_pane_spawn` piped, `smux_pane_spawn_pty` on `std.sys.pty` = ConPTY on
  Windows, `smux_pane_alive`, focus/active window, admission, typed Result
  capture). It had been lost in the 2026-09-29 transplant while its specs,
  `service.spl` fields and `pane_team.spl` callers survived — read the spec,
  not the file, for the contract.
- **PTY panes are screens, not logs.** `os.apps.smux.vt_screen` applies output
  to a cell grid (CUP, cursor moves, EL/ED, save/restore, scroll region,
  insert/delete). Without it a full-screen agent shows every frame it drew and
  dialog detection never clears.
- **pane_backend**: tmux when it answers a probe, smux otherwise (always on
  Windows). Enter is a separate keystroke after a 150 ms pause — codex/kimi
  treat text+`\r` in one write as a paste and never submit.
- **cs dashboard**: full-width status row and input row; left = roster/detail/
  log, right = selected agent's screen (`CsDashboard.screen`, filled by
  `cs_refresh`). `/key enter|esc|...` answers agent dialogs. PATHEXT lookup
  (`windows_executable_names`) finds `claude.exe`, `codex.cmd`, `kimi.exe`.
- **Evidence:** `test/03_system/app/llm_caret/cs_live_agents_system_spec.spl`
  (claude/codex/kimi answer 4711x3 on the right half, ~20 s each) and
  `caret_slang_local_hello_system_spec.spl` (Qwen2.5-1.5B via slang, Windows
  shim `build/sffi/slang_ggml.dll`). Seed defects fixed on the way:
  `doc/08_tracking/bug/interp_module_global_self_method_assign_reverted_2026-10-03.md`.
  Open: 0.5B models need the GGUF chat template
  (`caret_slang_local_ignores_gguf_chat_template_2026-10-03.md`); the workbench
  e2e manager seam spawns `agent_stub.shs` directly, which Windows cannot exec.

## Evidence rules specific to this feature

- "Check TUI rendering" means a **captured cell grid** written under
  `build/test-artifacts/` and asserted against the renderer's output — model it
  on `test/02_integration/app/ide/ide_feature_check_integration_spec.spl`. A
  source grep is not a capture.
- Source-text assertions are banned here and have burned this area before: a
  spec that asserts a file *contains* a symbol name passes while the function
  returns `[]` or is never called.
- A preview card never resizes the provider's PTY to the card's size. One
  canonical parser/screen model per terminal; previews consume snapshots.

## Update Rule

When research, requirements, architecture, design, tests, implementation,
verification, or release artifacts change for this feature, update this file
with the new links and current handoff notes — in the same commit as the work,
per `.claude/rules/vcs.md`.

## Handoff 2026-10-31

Windows seed-only sweep and remaining RED list, by cause: `.spipe/caret_suite_harden/state.md`. On Windows, the interpreter's descriptors 0..2 are the standard streams, shebang scripts spawn through the POSIX shell, and smux terminal input is `[u8]` until a complete scalar reaches the wire.

## cs navigation order (2026-12-16)

Drawn rows (TUI `_agent_list_text`, GUI `cs_gui_roster_indices`, a2ui
`caret_build_roster_snapshot`), `Ctrl+G <N>` and `Ctrl+G n/p` all use ONE order:
pins (in pin order), then launch order (`_roster_indices` with `mru=[]`). MRU is deliberately not part of it;
MRU navigation is not bound to any key. Trap: `/switch` bumps `d.mru`, so an
MRU-ordered roster reorders under the cursor — after `Ctrl+G 1..4`, n gave
slot 2 and p then gave slot 0, and pressing `Ctrl+G 2` twice could pick two
agents. Pinned by `cs_main_spec` (n/p wrap, slot-twice, row order).

## cs launch dialogs (2026-12-16)

`Ctrl+G c` and a bare `/new-session` line open the New CLI sessions dialog;
`Ctrl+G a` opens the host picker. Both live in `cs_launch_modal.spl`: one
immutable `CsLaunchModalV1` held beside the leader state in `cs_run_live` and
threaded through `cs_native_keys_modal_via` (`cs_native_keys_via` is the
modal-less wrapper the older specs call). While a modal is open it captures
every key and every mouse event. Esc, Ctrl+C and Ctrl+D close it; Enter
starts the launch, and stays open when nothing would launch. A left press
goes through `cs_launch_modal_click_v1`: it hit-tests the top layer's
controls (`cs_launch_modal_controls_v1`, same geometry as the overlay) and
makes the same transition as the equivalent key (row click = cursor move,
[Start] = Enter, [Cancel] = Esc, [-]/[+] = Left/Right on the count). Confirm runs `launcher_launch_lines_v1`, one `/launch <provider>
[--container <img>]` per enabled slot instance, through the same `exec_line`
as a typed line. The Environment toggle exists only when
`SIMPLE_CS_CONTAINER_IMAGE` names an image. `/launch` splits its line into
shell words, so an image with whitespace, a quote, a backslash or a leading
`-` is dropped (no container option) rather than injected as flags; and a
container environment with no image launches nothing instead of falling back
to native. On the terminal surface the chord
moves focus to the dashboard and opens the modal; the keys after it replay
into the modal.

The picker hosts come from the `/hosts` outcome
(`cs_launch_modal_hosts_from_reply_v1`): always `local`, plus the workers of a
`hosts-listed` reply (the raw `orchestrator:hosts` outcome). Every remote entry
carries `unsupported_reason` "remote off", so it cannot be selected until
remote placement is wired.
`[+ Add SSH host]` does nothing yet (P1c, `host_setup.spl`). No layout emits
an `OpenNewSession` / `OpenHostPicker` control, so the matching mouse arms in
`cs_run_live` are unreachable (TODO there: bind or delete; re-checked 2026-12-16 at
`src/app/llm_caret/cs_main.spl:1735`).

Trap: `launcher_overlay_rows_v1` counts every non-control code point as a
cell, so the rest of an ANSI SGR sequence would shift the row. While a modal
is open, cs paints it over `cs_frame_rows(..., styled_out = false)`. Closing
the modal brings the styled frame back. Pinned by `cs_launch_modal_spec`
(unit) and `cs_launch_dialogs_pty_spec` (real pty: open, Esc restores the covered rows, Tab/Right/Enter logs
`launch codex as a2`, Ctrl+G m then Ctrl+G c from the terminal surface, with a
stub `codex` on PATH). The seed does not dispatch `simple cs`; run
`simple run src/app/llm_caret/cs_main.spl` as `bin/cs` does.

## Orchestrator container plans (verified live 2026-12-16)

`/orchestrator launch-plan <plan.sdn>` with `environmentKind: "container"`
runs through the server's own worker (`_orch_caret_execute_worker_plan_v1`),
which issues cs `/launch <provider> --container <imageRef>` (+
`--container-network none` for `role: "reviewer"`). The container is named
`cs-<session>-orch-<hash>-<agent>` and `/orchestrator stop` removes it.
Plan fields: `imageDigest` is bare lowercase sha256 hex (the podman image
id, no `sha256:`), `imageArch` must equal the worker's `sosix_fs_host_arch()` (caret_session_service_v1.spl) (`aarch64`, not
podman's `arm64`). No mount field is needed for a stub: `cs_container_argv`
bind-mounts the provider binary resolved on PATH read-only at its host path,
so a stub `claude` runs inside stock alpine. Pinned by the second case of
`test/03_system/app/llm_caret/cs_orchestrator_live_spec.spl`
(SIMPLE_PODMAN_SMOKE=1). Landed #17816; pass result is as recorded by that lane, not re-run
in the 2026-12-16 doc lane. Live probe: `_orch_caret_live_probe_worker_v1`
(`caret_session_service_v1.spl:294`), worker-plan executor `:310`. Kimi trust and
the clean 3-CLI run: #17781, #17818; PTY driver for specs: `src/lib/nogc_sync_mut/ui_test/tui_pty_driver.spl` (#17773).

## Second worker process, loopback only, live (2026-12-16) — NOT remote-host evidence

Evidence class: two processes, one host, loopback, shared bearer token,
plaintext. No second machine, network, filesystem or arch is involved.
`cs_orchestrator_second_worker_live_spec` (slow_it) starts a second
`caret-serve --worker-id sim-a --controller-id <id> --disable-direct-local`
(own runtime dir and smux session; for `<id>` use the `controllerId` that
`/orchestrator status` prints, by default `caret-controller-<cs session>`),
drives `cs`: `/orchestrator start` -> `register-worker sim-a
<addr> <token from its server.sdn>` -> `probe-host sim-a --live` -> `status`
(`workerCount:2`) -> 65 s wait -> `launch-plan` with `workerId: sim-a` ->
`stop`. It asserts the receipt carries sim-a's `smuxSession`, the stub
`claude` is a direct child of the worker pid (cs and the worker get distinct
stubs; cs's must not run), the controller is gone after `stop`, and SIGTERM to
the worker reaps the worker and its agent.

Liveness: workers push no heartbeat; the controller's `probe-self` pull is
the only signal (`_orch_caret_live_probe_worker_v1` ->
`caret_registry_record_live_probe_v1`). Before, `probe-host --live` set only
the heartbeat (lease never renewed: unplaceable 300 s after registration) and
a second worker went `worker-stale` 60 s after its last probe (seen live).
Now an ok probe renews heartbeat + lease, a failed or not-ok probe clears the
heartbeat (fail closed), and `launch-plan` naming a stale or lease-expired
non-self worker probes it before placement. `auto_place` does not probe.

Ownership: `/orchestrator stop` stops only the controller. A registered worker
and its agents keep running until whoever started the worker stops it.
Traps: give the worker's pty a file for output (`sh -c 'exec ... > log'`) —
nothing drains the pane while a spec sleeps and its startup warnings fill the
pty and block it. Open gaps (not designed here): no controller identity check
on the worker (any caller presenting the worker's own id + token is accepted),
token in plaintext on the wire, no enrollment (todo 457). `register-worker`
refuses any address but `127.0.0.1:<port>` (`worker-addr-not-loopback`,
`caret_worker_listen_addr_check_v1`, `src/app/orchestrator/caret_worker_dispatch_v1.spl:450-455`): the controller would otherwise send the
worker token in plaintext off-host. The picker keeps `remote off`.
Filed 2026-12-16: `caret_worker_no_controller_identity_plaintext_token_2026-12-16`
(P2), `caret_launch_plan_live_probe_no_deadline_2026-12-16` (P3: the synchronous
pre-placement probe can block the serve loop past the cs client's 10 s read),
`caret_auto_place_skips_stale_second_worker_2026-12-16` (P3),
`caret_orchestrator_stop_no_drain_opt_in_2026-12-16` (feature; Ruling R-a: stop
correctly leaves workers it did not start).

## Restriction options

`simple cs` exits 2 on `--sandbox`, `--read-only` and the other restriction
options (`src/app/cli/_CliMain/unenforced_restriction.spl`), because `cs` enforces
none. Words after `--ctl`, `--monitor` and `--screen` are not checked: `/launch`
hands them to the agent program. The launchers `bin/cs` and `bin/caret_suite` (check in
`bin/caret`) and their `.cmd` forms refuse the same options; `caret_launcher_restriction_options_spec`
compares their list with the CLI's.

## cs command sweep (verified 2026-12-16; line loop/stdin and control port only; keybindings and mouse not exercised, no pty)

Run on `bin/local/simple.prev-20261216` (the then-current seed had the http_server
spawn-handle-0 regression fixed by #17842), stub `claude`/`codex` on PATH. Line loop (`printf ... | <seed> run
src/app/llm_caret/cs_main.spl <session>`) is the cheap way to drive commands:
/pin /unpin /max /min /restore /split /send /tell /all /broadcast /monitor
(--sdn/--json) /inspect /key-to /crashed /containers /reap /relaunch /cleanup-old
/sub list /capabilities /close and unknown-command all answer as documented. Headless `--control-port N` plus `--ctl N <cmd>`,
`--monitor N [--human|--sdn|--json] [tgt]`, `--screen N [tgt]` all work and
`--ctl N /quit` ends the server. (/browser, /caret continue, /a2ui, /split also answered in a manual run, not in the spec.) Repeatable spec:
`test/03_system/app/llm_caret/cs_command_sweep_system_spec.spl`.
Trap: client output is buried under visibility/parser warnings; read the tail.
The unreachable OpenNewSession/OpenHostPicker mouse arms in cs_main were deleted
(bug cs_mouse_open_new_session_variants_no_producer_2026-12-16; no cs layout emits those controls; openers are Ctrl+G c / Ctrl+G a / /new-session).

## tmux live check (2026-12-16, private tmux server `-L cst1`)

Exercised for real in tmux with `send-keys`: scv draft gateway process (health 200 with
bearer token, SIGTERM by pid, clean stop); `cs` TUI with stub claude/codex on PATH:
Ctrl+G p/n roster nav, Ctrl+G c dialog open and Esc close, Ctrl+G a host picker open
(local host listed) and Esc, `/pin 1`, `/max`, `/restore`, `/orchestrator start`,
`/hosts`, `/orchestrator launch-plan` (native stub, after the 60 s stale window),
`/orchestrator stop`, `/launch claude --container alpine` (podman container created),
SGR mouse click in the agent pane (header became `focus: terminal id5`), then
`/kill`, `/quit` (no cs, gateway, orchestrator or container left behind).
NOT exercised: remote hosts, real claude/codex CLIs, mouse wheel/double-click maximize,
and a click on a roster row (no effect: `doc/08_tracking/bug/cs_roster_row_click_does_not_select_agent_2026-12-16.md`).
Repeatable pty coverage: `test/03_system/app/llm_caret/cs_keybindings_pty_spec.spl`
(nav, dialog, /pin, /max, /restore) using `tui_chord`, `tui_wait_gone`, `tui_screen_has`; it does not click. Mouse was exercised only in the manual tmux run (`tui_click` has a unit test only).

## cs header click affordance (2026-12-16)

- `cs_header_buttons(cols)` (`cs_dashboard.spl`) is the ONLY owner of header
  button geometry: `[+new] [hosts]` right-anchored on row 0 at >= 60 cols,
  `[+new]` alone at 30..59, none below 30. Never recompute spans elsewhere.
- `_cs_live_layout_snapshot` turns them into `CaretHitControlV1`
  (`topbar:new_session` / `topbar:host_picker`); a press + release on the same
  control opens the launcher / picker via `_cs_modal_open`, the same path as
  Ctrl+G c / a. Pinned by cs_main_spec "cs header click affordance" and the
  SGR scenario in cs_launch_dialogs_pty_spec.
- The snapshot's roster/terminal rects come from `cs_agent_area` (the
  renderer's split), never a local `cols / 3`. A roster-row press + release
  routes `SelectRosterRow(row - roster_rect.y)`; cs_main selects through
  `_cs_switch_to_position`, the Ctrl+G <slot>/n/p `/switch` path. Agent rows
  start at screen row 2 (0-based) in both split and narrow frames.
- The snapshot takes `pane_mode` and whether the last frame showed a remote
  screen: no roster rect while maximized or narrow+remote (a click there must
  never `/switch`), full-width roster when minimized or narrow, and no header
  buttons while maximized (`cs_header_buttons(cols, pane_mode)`).
- A new `cs` top-level option must be added to `cs_options.spl`: `cs` exits 2 on
  an option it does not have. Words after `--ctl N`, `--monitor N`, `--screen N`
  and `/launch` are not checked; an agent program's own `--sandbox` is real.
