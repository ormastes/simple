# Caret local controller client

The Caret `orchestrator` command submits or inspects retained controller intent
through an explicitly selected compiled controller. Both applications must be
built through the admitted product toolchain. The source client alone does not
provide the controller binary or a running host execution service.

Use the same request UID for later inspection:

```text
simple_caret orchestrator /absolute/path/simple_orchestrator submit /absolute/controller/state controller-a request-a /absolute/agent.sdn agents reviewer
simple_caret orchestrator /absolute/path/simple_orchestrator inspect /absolute/controller/state controller-a request-a
```

The controller state root must already belong to the selected controller.
Submission selectors are the source document's namespace and resource name.
Paths with spaces must be quoted as one argument by the invoking shell.
The client never resolves an implicit executable from PATH.

Results are SDN. `confirmed: true` means the matching controller metadata
receipt passed validation; `executionAuthorized: false` remains explicit.
Retained intent or assignment does not mean an agent is running. This client
does not issue execution grants, perform provider startup, or attach smux.

Exit status 0 reports confirmed metadata, 1 reports an unconfirmed controller
attempt requiring reconciliation, and 2 reports invalid input before a child
was invoked. For timeout, process failure, malformed reply, or changed reply
identity, preserve the displayed original UID and inspect it. Do not assume
the failed response proves that no intent was retained, and do not replace the
UID to retry uncertain work.

The current reply schema accepts the local metadata protocol only. Future
runtime/host inspection fields require a coordinated client schema update.
The explicit executable path is not a pinned binary identity. See the design
document for bounds and the distinction between source checks and runtime
qualification: `doc/05_design/caret_orchestrator_client.md`.


## Caret Suite remote controller requests

The interactive `/orchestrator remote <config|-> <context|-> <server|->
<ssh-profile.sdn> <request.sdn>` command uses the shared Caret server context
and authenticated SSH gateway. The request is a canonical controller gateway
document. The profile's authentication and trust references must match the
selected server. Caret polls the request while the live dashboard runs.
In line mode use `/orchestrator remote-progress`. `/orchestrator remote-cancel`
requests local SSH transport cancellation. Preserve the original request UID
for reconciliation. For configuration discovery and request documents see the
[shared server guide](../tooling/orchestration_server_contexts.md).

Local session commands use the local Caret listener. Remote controller intent
and terminal attachment have separate authorities.


## Carbon Mouse-First TUI

The Caret workbench runs a mouse-first TUI using SGR 1006 coordinates
(`\x1b[?1000h\x1b[?1002h\x1b[?1006h`) decoded before keyboard routing:

- Top-bar controls `[+ New Session]` and `[Hosts]` open their modal layers via
  press/release hit-testing over the same `control_id` and `layout.revision`.
- Modal isolation prevents click leakage: clicks on top-bar controls or open
  dialogs are consumed locally (`consumed_locally: true`, `forward_seq: ""`)
  and never forwarded to a PTY/shell.
- Leader key chords (`Ctrl+G` prefix) mirror mouse actions:
  - `Ctrl+G c`: Create agent / `[+ New Session]`
  - `Ctrl+G a`: Agent navigator
  - `Ctrl+G u`: Next session needing attention
  - `Ctrl+G n` / `Ctrl+G p`: Next / Previous agent
  - `Ctrl+G f`: Toggle focus / maximize mode
  - `Ctrl+G r`: Review view
  - `Ctrl+G m`: Toggle composer / terminal focus


## 8-Step SSH Host Setup Wizard & Zero-Credential-Retention Contract

Adding a remote SSH host (for example `worker-b` at `192.0.2.20:22` with roles
`Worker + CS client`) progresses through an explicit 8-step state machine:
`verify` -> `connect` -> `check` -> `review` -> `provision` -> `enroll` ->
`client` -> `test` -> `completed`.

- **Host key verification (`verify`)**: Unknown fingerprints require explicit
  confirmation (`host-key-confirmation-required`); changed host keys hard-block
  (`host-key-changed-blocked`).
- **Private interactive `ask` prompt (`connect`)**: Interactive credentials are
  read only on a private controlling TTY with capture, keyboard recording,
  scrollback, and screen sharing suspended, and are **never** persisted in SDN
  state, environment variables, `ssh_argv`, or logs. Without a private TTY, Caret
  offers an external terminal rather than capturing inline.
- **Role & identity separation (`enroll` / `client`)**: Worker credentials and
  CS client profiles must stay distinct (`enroll-shared-worker-client-identity-forbidden`).
- **Lifecycle semantics**:
  - `Detach`: disconnects the local viewer while keeping the host and dirty worktrees intact.
  - `RemoveFromList`: removes the host from the local list without revoking the remote worker.
  - `RevokeWorker`: marks the worker draining and revoked while preserving any dirty worktrees.
  - `Uninstall`: refused (`uninstall-requires-drain-and-clean-worktrees`) until the worker is revoked and all dirty worktrees are clean.


## Typed Worker Dispatch, Single-Writer Pane Lease Fencing & Link-Loss Degradation

- **Typed dispatch**: Controller A validates `CaretLaunchPlanV1` (including
  `image_arch`, quotas, and `request_uid`), rejects `"local"` targets when
  `--disable-direct-local` is set (`direct-local-launch-disabled`), and dispatches
  over framed loopback TCP / SSH tunnel to the selected `worker_id`, recording
  the returned `CaretWorkerReceiptV1` (`allocation_id`, `container_id`,
  `workspace_digest`, `worktree_path`, `provider_pid`).
- **Idempotency**: Re-submitting the same `request_uid` with an identical plan
  reuses the existing allocation without duplicate billing; mutating the payload
  for an existing `request_uid` fails closed (`launch-uid-content-changed`).
- **Single-writer pane lease fencing**: `pane-attach` always attaches clients as
  read-only `Viewer` (`pane-input-unauthorized`, `pane-resize-viewer-forbidden`).
  Explicit `pane-take-control` bumps the monotonic fencing `epoch`, preserving
  the underlying `provider_pid` across `A -> B -> A` handoffs while rejecting
  stale leases (`writer-epoch-stale`, `writer-lease-expired`).
- **Link-loss degradation**: On transport drop, `remote_pane_writer_v1` immediately
  transitions to `DegradedReadOnly`, clears pending raw carry bytes with zero
  automatic keystroke/paste replay, requires a snapshot resync plus a fresh writer
  lease before writing again, and deduplicates `input_seq` at-most-once.
- **Drain & revoke**: `drain-worker` and `revoke-worker` prevent new placement
  (`worker-draining`, `worker-revoked`) while preserving sibling sessions and
  dirty worktrees.


## Stage A & Stage B Reproducible Verification Commands

Run from the repository root with `SIMPLE_LIB=src`:

```sh
SIMPLE_LIB=src bin/simple test test/01_unit/app/llm_caret/cso_04_ssh_host_setup_wizard_spec.spl --mode=interpreter
SIMPLE_LIB=src bin/simple test test/03_system/app/orchestrator/feature/cso_08_stage_a_simulated_worker_spec.spl --mode=interpreter
SIMPLE_LIB=src bin/simple test test/03_system/app/orchestrator/feature/cso_09_stage_b_ssh_worker_spec.spl --mode=interpreter
sh scripts/check/check-orchestrator-controller-sosix-only.shs
```
