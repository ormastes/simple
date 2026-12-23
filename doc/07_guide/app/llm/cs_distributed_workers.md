# Run and monitor agents from one Caret Suite session

Run from a release checkout with a deployed self-hosted Simple runtime and matching orchestrator. Substitute the installed Simple executable if this checkout lacks `bin/simple`. Pick a unique session name per job. Install and sign in to each provider CLI where it runs. For containers, prepare a local Podman image with the CLI and approved authentication available inside. Keep secrets out of command lines, shared transcripts and images.

## Choose a console

- **Terminal** — Run `bin/cs review42`. Type the slash commands below in its dashboard.
- **Desktop** — Run `bin/cs review42 --gui-native` for the OS window. `--gui` renders a frame. Use the terminal for commands missing from your GUI build.
- **Mobile** — From a phone SSH client with a terminal, connect to the controller host, enter the checkout and run the terminal command. To resume a TUI across disconnects, start it inside `tmux new -s review42` and reconnect with `tmux attach -t review42`. This path requires tmux and SSH. It does not require a mobile app or a public CS port.
- **One shell with a background controller** — Use the following sequence instead of starting the TUI. Wait for the listener before issuing commands. Keep the control port on trusted loopback. A client with access can send input.

```sh
bin/cs review42 --control-port 8765 &
bin/cs --ctl 8765 '/launch codex --worktree'
bin/cs --monitor 8765 --sdn
bin/cs --screen 8765 1
bin/cs --ctl 8765 '/send 1 Summarize the current changes'
```

Use the returned roster ID in place of `1`. Check the screen for login, workspace trust and quota prompts before sending work. A running process alone does not confirm a provider response.

## Launch locally or on an SSH host

Choose individual dashboard commands as needed. Replace `localhost/agents:review` with your image.

```text
/launch claude --worktree
/launch codex --container localhost/agents:review --worktree
/launch agy --container localhost/agents:review --worktree
/launch kimi --worktree
/containers
/switch 1
/send 1 Review the tests and report failures
```

For a remote container without worker registration, SSH into the worker, run CS there and use the same container command. For an existing SSH subscription, check `/sub list` and use e.g. `/launch claude@team --remote buildbox` with your subscription and SSH target. This selects the remote subscription's smux session. Use a targeted plan below for orchestrator placement.

## Dispatch from the controller

1. In CS run `/orch start`, `/orch status`, `/orch hosts` and `/orch probe-self`. CS starts the Simple orchestrator service. For self placement use the reported worker ID.
2. For a separate worker, run the following in a private worker terminal at the checkout root. Keep the process running.

```sh
runtime=$(mktemp -d)
printf 'Worker runtime %s\n' "$runtime"
bin/simple run src/app/orchestrator/main.spl caret-serve --runtime-dir "$runtime" --worker-id sim-a --controller-id caret-controller-review42 --session review42-worker --disable-direct-local --listen-addr 127.0.0.1:0
```

   Use the `controllerId` that `/orch status` prints.

3. Use the worker's private `server.sdn` in that runtime directory for `listenAddr` and `token`. Across hosts, forward its loopback port over SSH from the controller with `ssh -N -L 127.0.0.1:18765:127.0.0.1:WORKER_PORT buildbox`. Substitute the actual port. In a private dashboard run `/orch register-worker sim-a 127.0.0.1:18765 TOKEN` with the worker token. On the same machine use the actual listen address directly. Run `/orch probe-host sim-a --live` and stop on failure.
4. Prepare a `caret-launch-plan-v1` SDN file using the [container fixture](../../../../test/03_system/app/llm_caret/cs_orchestrator_live_spec.spl). Replace fixture values with the controller ID, unique request UID, project snapshot digest, revision, provider and profile. Set `autoPlace` to false, `workerId` to the chosen ID and `environmentKind` to `container`. Supply the worker's image reference, bare lowercase SHA-256 image ID and architecture. Run `/orch launch-plan /absolute/path/plan.sdn`, then `/orch inspect-uid UID`. Confirm placement against the worker receipt.
5. With valid pane coordinates and identity, use `/orch attach SID WORKER PANE GEN USER CLIENT`, then `/orch pane-output SID CLIENT`. For input, acquire control with `/orch take-control SID GEN USER CLIENT LEASE` before `/orch pane-input TEXT`. Finish with `/orch release-control SID` and `/orch detach SID`.

The [second worker spec](../../../../test/03_system/app/llm_caret/cs_orchestrator_second_worker_live_spec.spl) uses loopback and a native stub. The container fixture uses a stub too. Neither establishes live provider authentication, remote container execution over SSH or mobile GUI support. Check [live provider coverage](../../../../test/03_system/app/llm_caret/cs_live_agents_system_spec.spl) separately.

In the terminal and [native GUI](../../../06_spec/03_system/app/llm_caret/cs_tui_gui_agent_interaction_system_spec.md), attach before requesting control. Use the exact session ID, client ID and generation from the attachment. If any change, reattach before requesting a new lease. Refresh writer snapshots explicitly with `/orch pane-output SID CLIENT`.

After a disconnect or `/orch release-control`, request a fresh snapshot with `/orch pane-output SID CLIENT` before requesting control again. Check for `hasSnapshot=true`. If no snapshot arrives, reattach to the same target. Keep input paused until the display is synchronized and a matching grant has a positive integer epoch. The [writer checks](../../../../src/app/llm_caret/cs_orchestrator_v1.spl) reject stale displays and invalid grants.

A [signed read-only view](../../../06_spec/01_unit/app/llm_caret/remote_pane_view_v1_spec.md) supports `/orch pane-read`. Automatic reads require a verified ready view and wait at least two seconds. They pause during a pending read and stop after an uncertain response, revocation or end of file. Without a writer lease the GUI keeps rejected text in the composer. Save it before detaching because switching back to the local view clears it.

## Remote close by request UID is unverified

**Do not use `close-uid` for operational cleanup until release verification passes.** The typed reply decoder rejects malformed and contradictory acknowledgements. Its new system tests await runtime qualification. The [ownership checks](../../../06_spec/03_system/app/orchestrator/feature/caret_worker_close_v1_spec.md) and [reservation checks](../../../06_spec/03_system/app/orchestrator/feature/caret_worker_close_registry_v1_spec.md) describe only part of the protocol.

The source restricts this path to a tracked Podman reviewer without a worktree. Inspect the original controller’s `/orch inspect-uid UID` result for the job, worker and `closeNonce` in `receiptSdn`. A nonce alone does not establish a successful close.

If a close was already attempted and its reply is missing, inconsistent or `uncertain`, stop. Preserve worker records and inspect the owning host. Do not retry, relaunch, clean by agent ID or tear down the worker. A `CloseUncertain` reservation remains held. Even a `worker-close-not-finished` response requires a consistent negative acknowledgement (`ok=false`) and independent confirmation of clean exit before a retry could be considered.

## Close and check

- Save changes before `/close ID`. Check `/containers` and `git worktree list` on the execution host. For a crashed **Podman** attempt, inspect any retained worktree with `git -C PATH status`, save the changes elsewhere, clean up the failed attempt on its owning host and issue a fresh launch. Podman does not support `/relaunch`.
- Use `/relaunch ID` for a crashed `host-worktree` agent (including Windows) or a macOS Seatbelt attempt only when its recorded worktree still exists. Preview `/cleanup-old` before `/cleanup-old --apply` for clean exits at least one hour old. Reserve `/reap` for abandoned sessions because it affects every container sharing the session.
- For **controller-local agents only**, confirm the agent with `/orch inspect ID` before `/orch close ID`. Inspect `/orch crashed` before `/orch cleanup ID`. **Never pass a remote worker’s agent ID to controller cleanup.** Both services can have an agent named `a1`.
- For **worker-owned agents without a close nonce**, open a second terminal on the worker at the checkout root. Set `runtime` to the private directory printed in step 2. The client reads that service’s endpoint and token from its runtime directory. Run `bin/simple run src/app/orchestrator/main.spl caret-client "$runtime" status`, then repeat with `inspect ID` in place of `status`. Match the worker-local agent to the intended job before using `close ID` on that same endpoint. For a crashed attempt, check `crashed` before `cleanup ID`. If identity is unclear or the [close receipt](../../../../test/03_system/app/orchestrator/feature/caret_close_receipt_v1_spec.spl) reports a failure, retain the runtime directory and artifacts for inspection.
- Drain and revoke a registered worker with `/orch drain-worker sim-a` and `/orch revoke-worker sim-a` after jobs finish. Run `/orch stop` and `/quit`. For the headless example use `bin/cs --ctl 8765 '/close 1'` and `bin/cs --ctl 8765 '/quit'`.
- Stop the independent worker and SSH forward in their own terminals. Check `podman ps -a` on the worker. Remove only the private temporary runtime directory created for this job after reviewing retained artifacts.
- For a Git remote check use `git ls-remote origin HEAD`. For the separate [SCV read-only gateway](../../tooling/scv_readonly_gateway_v1.md), run its `scv gateway read` capabilities request and then `read_ref` for an allowed ref. Compare the returned object ID with Git for the same repository and ref. Neither check grants a CS pane attachment.
