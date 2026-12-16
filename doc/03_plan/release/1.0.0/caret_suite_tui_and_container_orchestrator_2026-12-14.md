# Caret Suite TUI and container orchestrator
## From one-machine simulation to an interactive SSH worker

**Design and implementation plan · 14 December 2026 · release/1.0.0**  
Source baseline [817586cba6b6](https://github.com/ormastes/simple/tree/817586cba6b659ce9103bfb5201916aa53be5f9c).  
Synchronized `origin/release/1.0.0` baseline: `49fb9e2bc99f680eb2231195b555e13b3e9c6abe`.  
Carbon Review & Replan: [caret_suite_tui_and_container_orchestrator_carbon_review_replan_2026-12-14.md](caret_suite_tui_and_container_orchestrator_carbon_review_replan_2026-12-14.md).

**First demonstration.** On workstation A, open CS, leave Local selected, and start a local terminal. Select a simulated worker and launch a containerized CLI. Switch back and forth without mixing input. Join from a second CS client, transfer control and resume after disconnect. Repeat with an enrolled Linux machine B using its IP, SSH user ID and an interactive password prompt. A real provider must answer inside B's container. Repeat with CS running on B itself against the same controller.

### 1. Scope and placement

| Role | Stage A · one physical machine | Stage B · two physical machines |
|---|---|---|
| Controller | A, dedicated test context and private state | A, same controller, reachable through the configured authenticated gateway |
| CS client 1 | A, developer terminal | A, developer terminal |
| CS client 2 | A, separate terminal and client identity. Also exercise a client container | B, native CS launched in an SSH terminal. Repeat inside a client container if supported |
| Execution target | A registered as a separate logical worker named sim-a, using its own service process, identity, root and isolated endpoint | B registered as worker-b with a fresh identity, its own root and renewable registration |
| Workload | Actual rootless container on A managed by sim-a | Actual rootless container on B managed by worker-b |
| Evidence | Exercises dispatch, session transport, isolation and recovery on one kernel | Adds installation, real network failure, foreign host identity and cross-host file transfer |

**Local always means the machine running the current CS client.** In CS on B, show “Local · B” separately from “worker-b · managed”. Selecting the managed row forces orchestrated execution even on B. Connecting to a controller never silently changes the creation target. Keep client, controller and worker roles separate even when co-located.

Initial qualification assumes Linux workers with rootless Podman, an existing provider entitlement and a compatible image. The controller and host service can run as native services. Also qualify a packaged controller container on A with its own persistent state volume and a restricted endpoint. Keep container execution with the worker. Avoid nested engines and host engine sockets inside CS or provider containers. Qualify Linux x86_64 first, then Linux ARM64, then macOS and Windows clients. Display unsupported combinations explicitly.

### 2. Existing release seams

| Source | What exists | Implementation consequence |
|---|---|---|
| [CS commands](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/llm_caret/cs_orchestrator_v1.spl#L599-L644) | Local service start/status, launch, inspect, send and lifecycle. Separate remote progress, cancellation, target and signed pane view | Keep command compatibility. Build typed requests behind mouse actions |
| [Service launch](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/orchestrator/caret_session_service_v1.spl#L251-L290) | Submits local controller intent and then invokes the dashboard action locally | Add explicit worker dispatch before local execution. A local launch receipt cannot qualify a remote test |
| [Gateway](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/orchestrator/controller_gateway_v1.spl) and [commands](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/orchestrator/command.spl) | Policy-bound transport, enrollment, host services, container planning and remote execution primitives | Reuse the installed gateway and controller. Verify provider task support separately from build/test support |
| [Authorization setup](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/orchestrator/host_auth_setup_command_v6.spl) and [help](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/orchestrator/help_v1.spl) | Distinct host service credential, Linux enrollment and provisioning commands, pane authorization | Provision through these contracts. SSH login alone cannot assign work |
| [Remote model](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/llm_caret/workbench/remote_pane_view_v1.spl) and [live loop](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/llm_caret/cs_main.spl#L1454-L1474) | Read-only remote surface. Showing it moves focus out of raw terminal mode | Add authorized writer, byte stream, resize and recovery. Retain viewer-only fallback |
| [Dashboard](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/llm_caret/cs_dashboard.spl#L837-L920) | Split roster, terminal, prompt and focus modes | Make the same geometry drive paint, click targets and per-pane resize |

#### Configuration

Use [server_config_load_v1](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/orchestrator/server_config_load_v1.spl#L79-L116) in CS and child services. Resolve explicit file, then `SIMPLE_SERVERS_CONFIG`, then `SIMPLE_SERVERS_SDN`, then the selected `SIMPLE_HOST_CONFIG` or default host file. At that step `SIMPLE_HOST_SERVER_CONFIG` overrides the host's server reference. Finally use the default servers file or built-in default. Report invalid explicit configuration. Keep Local usable on remote failure.

The [child environment list](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/src/app/llm_caret/cs_orchestrator_v1.spl#L331-L344) omits `SIMPLE_HOST_SERVER_CONFIG`. Pass the validated override to the service or pass the resolved configuration once. Test identical endpoint selection from CS and the spawned service. Keep `SIMPLE_ORCHESTRATOR_BINARY` and `SIMPLE_ORCHESTRATOR_RUNTIME_DIR` for local service discovery. Inside a client container use public endpoint references and client-specific identity provisioning. Host file paths may be inaccessible. Never copy an entire host environment.

### 3. Mouse-first TUI

Keep the accepted three-panel design. Exact host values below are illustrative.

```text
[+ New Session]  [Host: Local / dev-a v]  [Native v]  [Hosts]  [Grid]
[Codex] [Claude] [Gemini] [OpenCode]      [Templates] [Resume]

Host picker                                           [+ Add SSH host]
  Target        Hostname   OS / arch       CPU model       CPU    RAM used
> Local         dev-a      Linux x86_64    Ryzen 9950X     12%    21/64 GiB
  sim-a         dev-a      Linux x86_64    Ryzen 9950X     12%    shared
  worker-b      spark01    Linux arm64     GB10            24%    58/128 GiB
[Refresh]  [Test connection]  [Details]               [Cancel] [Select]

New CLI sessions                                      [Host: worker-b v]
Environment [Container v]  Image [Approved CLI image v]  [Check]
Project [simple]  Revision [release/1.0.0 @ pinned SHA]  [Sync preview]
[x] Codex  [profile v] [model v] [-] 1 [+]  Ready
[ ] Claude [profile v] [model v] [-] 1 [+]  Login required
[x] Separate worktrees   [ ] Start in grid     [Cancel] [Start 1 session]
```

- On first open, choose Local. A quick provider button uses the visible target and environment. On first remote use show the launch preview. Subsequent one-click launch requires a ready saved profile for that exact host and image.
- Show host alias and real hostname, OS/version, architecture, CPU model, cores/threads, CPU usage, RAM and freshness. Details show disk, engine, image platforms, capacity and connection errors. Show unknown metrics as unavailable. Share A's capacity between Local and sim-a to prevent double counting.
- Group sessions by execution host. A row click selects the session without changing the creation host. A terminal click requests input focus. Double-click maximizes. Clicking the composer exits direct input. Keep destination, role and connection state visible even at 80×24. The prompt has its own draft per session generation.
- Use terminal mouse reporting where available. Decode press/release, wheel and drag before keyboard routing. Hit-test the topmost dialog first. Activate only on release over the same enabled control and layout revision. Consume UI clicks locally. Forward pane-relative mouse events only when the child requests them and the viewer holds control. Restore terminal modes on exit.
- Keep Ctrl+G then n/p for switch, m for terminal, f for focus, r for minimize. Wire c to New Session, a to navigator and u to attention. Tab, arrows, Space, Enter and Escape operate dialogs. Disable broadcast by default. Require an explicit recipient preview for multi-send.

### 4. Add SSH host and test the remote client

```text
Hosts / Add SSH host
Alias [worker-b]    IP or DNS [192.0.2.20]    Port [22]
SSH user ID [developer]    Login [Interactive password v]
Roles [x] Worker   [x] CS client   [ ] Controller
[Verify host]  [Connect]  [Check prerequisites]  [Review installation]
[Enroll]       [Test container]    [Open remote CS]    [Done]
```

The example IP is a documentation address. Enter the actual address locally. The password prompt belongs to the SSH client on a private controlling terminal with echo disabled. Suspend CS capture, keyboard recording, scrollback collection and screen sharing for this step. Return to the wizard after SSH exits the sensitive phase. Never put the password in SDN, command arguments, environment, session logs, chat or test fixtures. Support SSH agent/key and interactive MFA where configured. If no private prompt is available, offer external terminal setup.

| Step | User sees | Completion condition |
|---|---|---|
| Verify | Host and port, key fingerprint, known or new | User compares a new fingerprint with an independently supplied value. Block a changed key pending administrator resolution |
| Connect | Interactive login, cancel or retry | Authorized SSH session for the selected user. No automated password retry |
| Check | OS, CPU, disk, rootless runtime, TTY, network route to A, package compatibility | Report each missing prerequisite and its remedy. No silent elevation |
| Review | Packages, digests, install locations, service scope, controller alias and requested roles | Show existing installation differences. Reuse compatible binaries and request explicit approval for persistent changes |
| Provision | Signed target package, host service and optional CS binary | Verify release digest and architecture. Stage atomically, health-check, keep previous version for rollback |
| Enroll | Pending approval → registered → healthy | Bind controller approval to B's host ID, provision independent host credentials, start the host service, verify heartbeat and available capacity |
| Client | B's controller reference and user-scoped client profile | CS on B can list permitted sessions through A. Worker identity is never lent to the client |
| Test | Container probe → interactive shell → provider | Inside B's selected image, verify CLI version, account readiness, workspace and terminal. Offer direct provider login through its own private flow if required |

Use SSH for interactive setup and the existing configured transport where required. Do not retain a password for unattended reconnects. If a persistent transport needs noninteractive authorization, use an approved separately provisioned identity or report setup incomplete. Never silently alter sshd settings. Distinguish **Detach**, **Remove from list**, **Revoke worker** and **Uninstall**. Revoke drains new assignments first and preserves uncommitted work.

### 5. Execution and session ownership

```mermaid
flowchart TD
  A["CS on A"] --> G["Configured gateway on A"]
  B["CS on B or second client"] --> G
  G --> C["Controller and session registry"]
  C --> S["sim-a host service"]
  C --> W["worker-b host service"]
  S --> P["Managed container on A"]
  W --> Q["Managed container on B"]
  Q --> T["Provider CLI in PTY"]
```

1. CS resolves the target to a stable worker ID and obtains a fresh capability snapshot. Auto placement is opt-in. Reject a stale, offline or incompatible selection without redirecting to Local.
2. Build a typed launch plan with group ID, per-row request UID, worker ID, image digest, project snapshot, role, provider profile reference, resource budget and PTY size. Persist request and plan digest before dispatch. Use the same UID to inspect an uncertain outcome. Reject changed content under the same UID.
3. The controller authorizes the task, reserves capacity and sends a bounded grant to the chosen worker. Reuse existing agent task and pane contracts. Extend them with a provider-session operation where needed. No arbitrary shell command from UI fields.
4. The worker materializes a pinned SCV snapshot or approved Git revision in its own workspace. Offer a reviewed patch for uncommitted inputs. Exclude credentials and irrelevant build outputs. Verify the digest. Allocate separate writable worktrees per writer. Restrict reviewers through read-only mounts. Present changes as a diff or SCV branch for explicit integration.
5. Start an image matching the worker architecture with the selected profile, resource limits, project mount and provider network policy. The worker owns smux and the container PTY bridge. The provider process runs inside the container. Keep the PTY alive across client detaches. Never substitute a host process when container startup fails.
6. Return a worker receipt containing worker ID, allocation, container ID, image digest, workspace digest, provider process identity, smux pane and generation. Display Running only after live process and pane checks. Mark provider readiness separately. Keep retained intent, process started and provider answered as distinct evidence.
7. Attach via the authorized gateway. Separate reliable controller operations from bounded terminal traffic. Use a stream if supported, otherwise ordered bounded reads with sequence cursors. Keep the existing signed view as the fallback. The client cannot promote itself to writer.

#### Proposed contract additions

| Operation | Required behavior |
|---|---|
| ListHosts / Probe | Return capability revision, last heartbeat, runtime and provider checks. Mark stale rows and expire placement independently |
| Launch / Inspect / Cancel | Idempotent per row. Start with two concurrent launches per worker. Preserve successful siblings. Reconcile ambiguous results before retry |
| Attach / TakeControl / Release | Bind user, client, worker, session, pane, generation, permission and expiry. One writer per session. Grant handoff only after release, approved transfer or expiry |
| Output / Snapshot | Ordered frames with sequence and dimensions. Bound per-client queues. On gaps request a fresh terminal snapshot. A slow viewer cannot stall the process |
| Input / Resize | Validate writer lease and epoch at the worker. Deduplicate input sequence numbers. Reject stale generations. Apply dimensions from the controlling client only |
| Detach / Close / Recover | Detach preserves the process. Close targets one allocation and previews dirty state. Crash recovery preserves changes and increments generation on relaunch |

On link loss switch immediately to read-only, retain the last frame with an age label and stop accepting raw input. Reconnect with bounded backoff, revalidate identity and acquire a fresh writer lease. Never replay uncertain keystrokes or partial paste. Resynchronize the display before enabling input. A restarted service reconciles retained allocations with the engine before accepting duplicate work. Show unknown ownership as recovery required.

### 6. Reproducible verification runbooks

#### Baseline · existing command surface

Use an isolated test account/context and current compiled CS and orchestrator binaries. Verify a fresh runtime directory and a clean disposable project. From a real terminal in the checkout run `bin/cs cs-lab`. In CS use the following release command forms. Replace placeholders with approved local values. Start a dedicated service only if the test instance is absent.

```text
/orchestrator start --runtime-dir <absolute-private-lab-dir>
/orchestrator status
/orchestrator launch codex --container <approved-image> --worktree
/orchestrator inspect
/orchestrator send <agent-id> Reply with CARET_LOCAL_OK
/orchestrator inspect <agent-id>
```

Record the resulting allocation and output before closing. Use `/orchestrator close <agent-id>` only for the disposable test session after inspecting changes. This baseline qualifies the local command path only. The stages below require the new UI and worker integration. Existing remote commands take configuration, profile and request artifacts. The TUI should construct those internally.

#### Stage A · current host, two clients, real container

1. Create a private lab context on A. Start controller A and sim-a on distinct endpoints with separate identities and runtime directories. Route sim-a through the configured gateway on loopback or an isolated bridge. Inside a client container use the network's controller service name, since its loopback names the client itself.
2. Start CS-A1 and CS-A2 from independent terminals with separate user-scoped client identities. Both must discover the same controller. Keep normal Local launch available. Repeat CS-A2 from a client container with a TTY, a public configuration snapshot and restricted client authorization.
3. Select sim-a → Container → approved shell fixture. Disable the direct local launch adapter in this test. Issue a unique harmless marker and verify it through the worker's container inspection and the client screen. Match the request UID and container ID. Check a fixture file exists only in that container workspace. A hostname alone is insufficient evidence.
4. Send text, Enter, arrow keys, Ctrl+C to a disposable foreground task, Korean text and a multiline paste. Resize split → maximized → split and compare the child-reported PTY dimensions to each painted pane rectangle. Check a mouse click on New Session never reaches the shell.
5. Attach CS-A2 as viewer, attempt input and resize, and assert no changes. Transfer control explicitly, then verify CS-A1 loses write access. Disconnect the current writer during an input request, reconnect and confirm the marker occurs at most once.
6. Launch two provider rows, fail one fixture deliberately, retry that row and count containers. Then use an authenticated real CLI in the approved image. Ask it to read a random marker from a disposable workspace file and return it without editing. Compare with the stored value. Report a missing account as blocked.
7. Stop sim-a during an attempted launch. Assert no local fallback. Restart, inspect the original UID, recover or report a definitive failure. Repeat with a controller restart and a CS restart. Remove only lab-owned resources after verifying worktree preservation.

#### Stage B · physical SSH worker and remote CS

1. On A choose Hosts → Add SSH host. Enter B's address, port and ID, verify identity and use the private password prompt. Select Worker and CS client. Capture a redacted prerequisite report, installation approval and enrollment receipt. Confirm B can reach A's gateway using the chosen network path.
2. Select worker-b explicitly. Start a new managed container using an image pinned for B's architecture. Independently inspect the allocation on B through the worker service and engine. Confirm A did not launch a corresponding local container. Compare actual worker identity, container ID and workspace digest.
3. Start one real LLM CLI inside that container. Complete provider login if required. Repeat the file-marker test. Verify a second turn retains context and a disposable file change appears only in B's session worktree. Preview the returned diff on A.
4. From A choose Open remote CS to start a normal interactive SSH terminal running the installed CS on B. Choose the same controller and explicitly attach to the existing session. Verify viewer mode, transfer ownership to B, send a second prompt and observe it from A. Detach B, return control to A and prove the process identity is unchanged.
5. From CS on B create a second session using worker-b · managed. Verify it appears on A with a distinct UID and worktree. Switch between both sessions while output streams. Test a viewer without launch permission. Verify no state-changing requests are accepted.
6. Close the SSH terminal, interrupt the lab transport and allow the worker lease to expire in separate tests. Confirm the controller differentiates a disconnected viewer, unreachable worker and exited provider. Recover the terminal without automatic replay or duplicate billing from repeated launch.
7. Close one test session and verify its sibling survives. Export the approved diff, drain the worker and revoke the lab registration if temporary. Verify no managed test containers, temporary credentials or abandoned reservations remain. Preserve any dirty worktree until explicitly resolved.

### 7. Implementation backlog and release gates

Proposed module names and SSpec IDs below are new. Use Simple and SHS for implementation and test drivers. Keep UI rendering pure, host operations asynchronous and action handlers common to TUI, CLI and later GUI.

| Order | Deliverable and source ownership | Acceptance gate |
|---|---|---|
| P0 | Freeze baseline binary digests, context, fixtures and receipt schema. Add config parity tests to server_config_load_v1 and cs_orchestrator_v1 | Local baseline captured. Missing binaries clearly reported. STATUS (as recorded by the landing lane, not re-run) 2026-12-16: config parity specs landed #17274 (`cso_01_config_parity_spec`); a clean 3-CLI live run landed #17781/#17818 on the Rust seed, but a frozen binary-digest baseline receipt was not verified; no self-hosted baseline (BLOCKED, todo 1445 / AC-12) |
| P1a | workbench/host_picker, session_launcher, mouse_router and cs_main event integration | Mouse and keyboard drive identical typed actions. Local remains default. STATUS 2026-12-16: PARTIAL. Modules landed #17288, dialog and host picker wired #17805 (`cs_launch_modal_spec`, `cs_launch_dialogs_pty_spec`); the `OpenNewSession`/`OpenHostPicker` mouse arms are still unreachable (`src/app/llm_caret/cs_main.spl:1735`), so keyboard and click parity is not met for those two |
| P1b | Orchestrator inventory, lease and worker-dispatch adapter, isolated sim-a fixture | Remote-only path produces real worker receipt on A with direct launch disabled. STATUS (as recorded by the landing lane, not re-run) 2026-12-16: MET on loopback only: second `caret-serve` process with `--disable-direct-local` produces a receipt (#17845, `cs_orchestrator_second_worker_live_spec`); native and container launch-plan live #17792/#17816. Not a remote host: BLOCKED second host; non-loopback bind and TLS are OWNER-DECISION |
| P1c | workbench/host_setup and orchestration provisioning adapter | IP/user/password setup review, cancellation and rollback pass on disposable host |
| P2 | Integrate remote pane writer, smux transport, resize, reconnect and CS-A2 | Stage A passes including the client-container variant |
| P3 | Install B worker and B client, run two-way launch, attach and provider verification | Stage B passes on two physical machines |
| P4 | Compatibility, stress, packaging, help and operational documentation | Produce native evidence for each supported host, image architecture and provider |

P1a–c can proceed independently after P0. P2 needs P1a and P1b. P3 also requires P1c. Do not block local-only shipping on optional remote features. Keep remote write controls unavailable until qualified.

| SSpec ID | Layer and assertions |
|---|---|
| CSO-01 | Unit · explicit config, environment precedence, host override, unavailable path and child parity |
| CSO-02 | Unit · creation target independent of selected session, stale inventory, disabled controls, keyboard and mouse parity |
| CSO-03 | TUI · 80×24, 120×40, 160×48, Unicode width, dialog clipping, wheel, drag, escape, no click leakage |
| CSO-04 | Setup · new or changed host key, cancelled prompt, wrong password, MFA, missing runtime, incompatible package and interrupted enrollment. Use a fake prompt for CI and check logs contain no test secret |
| CSO-05 | Integration · force simulated routing, reject mismatched worker receipts, duplicate requests, quota exhaustion and stale reservations |
| CSO-06 | Integration · per-writer isolation, read-only reviewer, image architecture mismatch, provider unavailable and partial group retry |
| CSO-07 | Stateful · reorder, resize, switch, detach, take control and restart across 1,000 seeded operations. Zero wrong deliveries or simultaneous writers |
| CSO-08 | System · Stage A with real engine, second client, controller restart, bounded queues and exact resource cleanup |
| CSO-09 | System · Stage B, native client on B, independent execution evidence, real provider exchange and diff return |
| CSO-10 | Resilience · uncertain launch, service restart, stale frame, partition, expired writer, control transfer and no input replay |

**Performance proposals.** Record release build, CPU, RAM, RTT, terminal dimensions and provider count. At 50 sessions across five logical hosts target p95 selection-to-cached-frame ≤100 ms. Measure input-to-echo with a PTY fixture independently of model latency. Target p95 ≤100 ms on loopback and ≤measured RTT + 100 ms on a stable LAN. Track fresh-frame latency separately. Record cold image pull, warm container start, provider ready and first response independently. Run a one-hour churn test and compare CPU, RSS, queue depth and worktree storage to the local baseline. Fail on unbounded growth, lost ownership or orphaned test processes.

**Evidence and sign-off.** Save one redacted bundle per stage with branch SHA, package digests, host/runtime matrix, request-to-container mapping, ordered lifecycle events, terminal cell captures, measured timings, SSpec verdicts and cleanup inventory. Exclude prompt secrets, authorization material, provider login screens and private source. Distinguish passed, failed, blocked and untested. Record independent verdicts for local baseline, simulated worker, physical worker, remote CS client, interactive PTY and live LLM. A mock or shell result never qualifies the provider lane.

**References.** [OpenSSH host verification](https://man.openbsd.org/ssh_config.5#StrictHostKeyChecking) · [Podman interactive exec](https://docs.podman.io/en/stable/markdown/podman-exec.1.html) · [Simple controller receipt semantics](https://github.com/ormastes/simple/blob/817586cba6b659ce9103bfb5201916aa53be5f9c/doc/07_guide/app/llm_caret_orchestrator_client.md).
