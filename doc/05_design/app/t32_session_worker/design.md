# T32 Session Worker (Milestone 4) — Design

Plan: `auto_debug_plan.md` M4 ("T32 execution via worker"). Broker it plugs into:
`doc/05_design/app/debug_session_broker/design.md` (lane `work/debug-broker-design-20261208`,
not yet landed — § 8 `BrokerBackendV1` is treated here as a frozen *assumed* contract).
Sibling: CI failure contract `doc/05_design/app/debug_ci_failure_contract/`.

## 1. Decision

The T32 side of `simple t32` becomes a **worker** behind the shared broker: the
broker resolves `<daemon>/t<sid>`, serializes control, and checks incarnation;
the worker owns the t32rem/RCL connection and implements the five
`BrokerBackendV1` ops. Nothing else crosses the boundary. The existing bridge
(`examples/10_tooling/trace32_tools/t32_cli/bridge.spl`, reached as
`src/app/t32_cli` via symlink) and the MCP tools keep working unchanged for
the human TTY path; the worker reuses their process-state registry
(`app.mcp_t32.session_state`) rather than adding a second one.

Pure Simple, MDSOC+: identity/binding/state-classification are PURE modules
with injectable exec seams; only the worker loop touches t32rem.

## 2. Defects fixed or specified (from plan § T32 bullets)

| # | Defect in current bridge | Fix | Status |
|---|---|---|---|
| W1 | IDs minted as `"t32_" + str(SESSIONS.len()+1)`: close + open **recycles** the closed ID; a stale handle addresses a different connection silently | `session_identity.spl`: monotonic `T32SessionIdAllocator` + owner incarnation; IDs `t32_<inc>_<seq>`; `t32_session_id_check` → `Live/NotFound/Stale/Malformed` | **landed in this PR**, spec green |
| W2 | `bridge_cmd_run` reads `MCP_T32_CURRENT_SESSION` and `MCP_T32_CURRENT_CORE` at different points; a `core select` from another client mid-op moves the command to another core | `T32OpBinding {session_id, core, incarnation}` snapshotted once at op entry (one lock-free read of immutable values); every exec of the op uses the binding; wrong core → `wrong_core` error, not `not_found` | spec (in-dev) |
| W3 | `sessions close` only drops the registry entry; no distinct detach/reset; continue is a raw `Go` | `T32WorkerOp: Select/Continue/Close/Detach/Reset/Observe`, distinct history verbs; default `Close` = release lease only (no Go/Break/SYStem.Down); `Detach` = `SYStem.Mode NoDebug`; `Reset` = `SYStem.Up` + confirmation | spec (in-dev) |
| W4 | "job finished" (PRACTICE.STATE()=0), "target halted" (STATE.RUN()=0) and "probe disconnected" (PING fails) all collapse into one scalar result | `T32ObservationState: JobFinished | JobRunning | TargetHalted | ProbeDisconnected`; PING checked first, then PRACTICE.STATE, then STATE.RUN; job finished ≠ stop | spec (in-dev) |
| W5 | `bridge_cmm_run` sets `MCP_T32_AREA_READY = true` after `AREA.Create/Select` **without reading rc**; `WinPrint.AREA` output is returned with no cursor, so a re-read duplicates lines | `t32_area_cursor_advance(cursor, stdout, rc)` advances only on `rc == 0`; `AREA_READY` set only when both setup commands return 0 | spec (in-dev) |
| W6 | No `--session <daemon>/t<sid> --core N`; no `t32 help bg|daemon` | flags parsed in `src/app/t32_cli/mod.spl` dispatch, resolved through broker `selection.spl`; help text comes from broker `help.spl` (shared with `simple debug`) | brief item |

## 3. Module layout

```
src/app/mcp_t32/
  session_identity.spl   PURE  allocator, parse, check, incarnation_from      (W1, this PR)
  session_state.spl      STATE MCP_T32_SESSION_IDS + t32_session_id_next()     (W1, this PR)
  session_worker.spl     PURE  T32OpBinding, T32WorkerOp, T32ObservationState,
                               t32_bind_op, t32_observe_with_exec(op, core, exec),
                               t32_lifecycle_verb, t32_area_cursor_advance       (W2-W5)
  worker_backend.spl     IO    impl BrokerBackendV1 for the T32 worker; owns the
                               t32rem exec closure passed into session_worker    (M4 wiring)
```

Exec seam: `fn(text) -> (text, i64)` — the same shape as `bridge_exec`. Specs
inject a scripted peer; production passes `\cmd: bridge_exec(session, cmd)`.

## 4. Identity

Local IDs: `t32_<incarnation>_<seq>` (this PR). Incarnation =
`t32_incarnation_from(getpid(), start_ms)`, seeded lazily on first open so
`help`/offline catalog stay startup-light. Qualified IDs `<daemon>/t<sid>` are
minted by the broker (`ids.spl`, sid prefix `t`); the worker maps
`QualifiedSessionId → local t32_<inc>_<seq>` in a `{text: text}` it owns. A
request whose incarnation ≠ live → broker replies `owner_lost`; the worker's
own `Stale` check is the defence when the bridge is used without a broker.

## 5. Observation mapping onto `SessionObservationV1`

| worker state | `stop_generation` | `detail` |
|---|---|---|
| `JobRunning` | unchanged | `practice running` |
| `JobFinished` | unchanged (**not a stop**) | `practice finished rc=<n>` |
| `TargetHalted` | +1 | `halted pc=<..> core=<n>` |
| `ProbeDisconnected` | unchanged | `probe disconnected: <ping stderr>`; record marked unreachable |

`output_cursor` = AREA cursor (W5). A bare AREA line is observation, never a stop.

## 6. CLI

```
simple t32 [--daemon NAME] sessions open <host> <port> <name> <arch>
simple t32 --session lab/t9 --core 0 status|cmd|cmm|area
simple t32 help bg | help daemon
```
Resolution order (broker § 5): explicit daemon + qualified id (must agree) >
qualified id > task selection > local default. `--core` is part of the op
binding, never process state.

Owner (2026-12-09, Fable review P0-2): with a daemon selected, `sessions open`
calls `broker_ensure_owner_kind(root, daemon, "t32", ...)` (`app.debug_broker.spawn`),
which reuses a live owner or spawns `debug_owner_main_v1.spl <root> <daemon> --kind=t32`
detached. The kind travels in argv (a WMI-spawned owner inherits no env); the owner
publishes `<root>/<daemon>/kind` before answering pings, mints `t<n>` sids, and serves
the T32 worker backend over the live port (`t32_mcp/worker_port_live.spl`). A live owner
of another kind is refused, never reused. Cross-process proof:
`test/02_integration/app/t32_session_worker/t32_broker_owner_cross_process_spec.spl`
(fake port fixture). Owner loss (P1-5): the CLI checks the daemon lock holder and the
published incarnation before sending and after a deadline miss; a dead or replaced owner
is `status=owner_lost` at once, and a failed mutation pre-observe is reported without a
second wait.

## 7. Out of scope / open questions

- Broker branch not pushed at design time; § 8 trait shape copied verbatim and
  must be re-checked when it lands (owner: broker lane).
- Whether `Reset` requires an interactive confirmation when driven by an agent
  (plan says "keep confirmations"); proposal: `--yes` flag, else refuse.
- `McpT32Session.id` consumers that assume the legacy `t32_<n>` shape: none in
  `src/`, one literal fixture in `mcp_t32_state_diff_spec.spl` (unaffected).
- Hardware evidence: all specs are synthetic; a lab-run transcript is required
  before any "board/probe verified" claim (`.claude/rules/board-runnable.md`).
