# Debug Session Broker (Milestone 2) — Design

**Date:** 2026-12-08 · **Plan:** automatic debugging decision record (§1 mode auto-select, §3 launch/selection/help, §4 contracts, §9 milestone 2) · **Branch:** `work/debug-broker-design-20261208` · **Base:** `release/1.0.0`
**Sibling lanes (plug into this, do not widen it):** CI failure contract `doc/05_design/app/debug_ci_failure_contract/`, T32 worker `doc/05_design/app/t32_session_worker/`.
**Impl brief:** `impl_brief.md` (one PR per work item). **Specs:** `test/01_unit/app/debug_broker/*_spec.spl` (written first, `@tag:in-development`).

## 1. Decision

Add one new MDSOC+ module `src/app/debug_broker/` that gives `simple debug` and `simple t32` a shared
*local session broker*: a per-user named daemon that owns debug sessions, hands out qualified
non-recycled IDs `<daemon>/<sid>`, and serialises control through a versioned, idempotent file-IPC
request/reply. The broker **resolves and serialises**; it does not own a backend. Backends (live
DebugServiceV1 in M3, T32 worker in M4) plug in through one frozen trait. Everything that can be
pure is pure (no I/O, immutable values, lockless); I/O lives in three thin shell files.

Corrections to the plan found in source:
- The T32 CLI lives in `src/app/t32_cli/` (`mod.spl` grammar, `session.spl` registry), not `examples/10_tooling/trace32_tools/t32_cli/`.
- `std.daemon_sdk.daemon_ensure_responsive` (`src/lib/nogc_sync_mut/daemon_sdk/client.spl:41`) kills the lock owner after **one** failed ping. That is exactly what §2 forbids for a debug owner, so the broker never calls it (see §6).
- `DebugWireV1` (`src/lib/common/debug/contracts_v1.spl:30`) already carries `version/request_id/session_id/operation/domain/command/payload`. The broker reuses it as the inner wire and adds a header; it does not define a second wire.
- "Paths with a slash are bundles" (§2) does not survive qualified IDs, which also contain a slash. §5 pins the rule.

## 2. Module layout (MDSOC+)

```
src/app/debug_broker/
  __init__.spl      re-exports the public surface below
  ids.spl           PURE  QualifiedSessionId, DaemonName, parse/format, grammar
  state.spl         PURE  SessionRecordV1, TargetState, SessionState, transitions
  protocol_v1.spl   PURE  BrokerRequestV1 / BrokerReplyV1 <-> DaemonRequest/DaemonResponse fields
  dedup.spl         PURE  RequestLedgerV1: admit(req) -> Fresh | Replay(reply) | Conflict
  selection.spl     PURE  session selection order; mode auto-select (§1 of plan)
  cursor.spl        PURE  output/stop cursor arithmetic for `wait --after N`
  help.spl          PURE  `help bg`, `help daemon` topic text (shared by debug and t32)
  backend.spl       PURE  trait BrokerBackendV1 + SessionObservationV1 (FROZEN for M3/M4/M5)
  registry.spl      SHELL daemon registry: list / use / current (atomic file publish)
  transport.spl     SHELL client side over std.daemon_sdk (submit_and_wait) + owner health
  owner.spl         SHELL owner loop over std.daemon_sdk.DaemonRunner; applies ledger + state table
```

Business (ECS-style) layer = the pure files; outer MDSOC shell = `registry/transport/owner`. Only the
pure files get unit specs in this milestone. No class inheritance; `BrokerBackendV1` is a trait.

Filesystem layout (owner-private, mode 0700 where supported):
```
.simple/debug/daemons/<name>.sdn        daemon record (endpoint dir, pid, incarnation, started_at)
.simple/debug/daemons/current           selected daemon name (temp+rename publish)
.simple/debug/<name>/lock               std.daemon_sdk PID lock
.simple/debug/<name>/incarnation        monotonic i64, bumped on every owner start
.simple/debug/<name>/next_sid           monotonic i64, never reset (non-recycled sids)
.simple/debug/<name>/req/ res/          std.daemon_sdk request/response spool
.simple/debug/<name>/sessions/<sid>.sdn published SessionRecordV1 (temp+rename)
.simple/debug/<name>/<sid>/output.jsonl M5 output journal (path reserved here, written in M5)
```

## 3. Identity (`ids.spl`)

```simple
pub struct DaemonName: value: text               # ^[a-z][a-z0-9_-]{0,31}$
pub struct QualifiedSessionId:
    daemon: DaemonName
    sid: text                                     # ^[a-z][0-9]+$   e.g. "d17", "t9"
    incarnation: i64                              # owner incarnation that minted the sid
pub fn qualified_id_parse(s: text) -> Result<QualifiedSessionId, text>   # "host/d17" ; incarnation = 0 (unknown)
pub fn qualified_id_format(id: QualifiedSessionId) -> text               # "host/d17"  (incarnation never printed)
pub fn qualified_id_with_incarnation(id, inc: i64) -> QualifiedSessionId
pub fn qualified_id_grammar_ok(s: text) -> bool
pub fn next_sid(prefix: text, counter: i64) -> (text, i64)              # ("d18", 18) — pure; counter persisted by owner.spl
```
- `sid` prefix: `d` = Simple inferior, `t` = T32 connection. The counter is per daemon name, persisted in `next_sid`, written temp+rename **before** the session is published. A sid is never reused, even across owner restarts.
- `incarnation` is persisted separately and carried in every request and record. A request whose incarnation differs from the live owner's → reply `owner_lost` with the current incarnation. Do **not** reuse `session_descriptor_new`'s `s{pid}_{now}_{seq}` (in-process, recyclable).

## 4. Session state (`state.spl`)

```simple
pub enum TargetStateV1:  Launching | Running | Stopped | Exited | Unknown
pub enum SessionStateV1: Attached | Detached | Lost | Closed
pub struct SessionRecordV1:
    id: QualifiedSessionId
    backend: text                 # "simple" | "t32"
    target: TargetStateV1
    session: SessionStateV1
    stop_generation: i64          # +1 on every confirmed stop
    output_cursor: i64            # last published journal seq (M5 writes it; 0 here)
    last_observed_at: i64         # unix micros
    core: text                    # "" for Simple, "0".. for T32
pub fn record_new(id, backend, now) -> SessionRecordV1                     # Launching/Attached, gen 0
pub fn record_on_stop(r, now) -> SessionRecordV1                           # Stopped, gen+1
pub fn record_on_resume(r, now) -> SessionRecordV1                         # Running (gen unchanged)
pub fn record_on_exit(r, now) -> SessionRecordV1                           # Exited
pub fn record_on_owner_restart(r, now) -> SessionRecordV1                  # session = Lost
pub fn record_close(r, now) -> SessionRecordV1                             # session = Closed
pub fn record_encode(r) -> {text: text} ; pub fn record_decode(f) -> Result<SessionRecordV1, text>
```
All transitions return a new value (immutable; lockless). `owner.spl` publishes the new record by temp+rename, which is the only "lock".

## 5. Selection and mode (`selection.spl`)

```simple
pub struct SelectionInputV1:
    explicit_daemon: text          # --daemon
    qualified_id: text             # positional or --session
    task_daemon: text              # runner-passed task context (env SIMPLE_DEBUG_DAEMON)
    task_session: text             # env SIMPLE_DEBUG_SESSION
    current_daemon: text           # registry `current`
pub fn select_session(i: SelectionInputV1) -> Result<SelectionV1, text>
    # order: explicit daemon + qualified id (must agree, else Err "daemon mismatch")
    #      > qualified id > task selection > local default (current_daemon, no session)
pub enum DebugModeV1: Background | Interactive | Ci | Script
pub struct ModeInputV1: flag_bg: bool; flag_interactive: bool; flag_ci: bool; env_ci: text; agent_ctx: bool; stdin_tty: bool; stdout_tty: bool
pub fn select_mode(m: ModeInputV1) -> Result<DebugModeV1, text>
    # explicit flag (two flags = Err) > CI env ("true"/"1"; "false" is false) > agent_ctx -> Background
    # > both tty -> Interactive > otherwise Script.  Missing TTY alone never means Background.
pub enum ResourceKindV1: SessionRef | BundlePath
pub fn classify_inspect_resource(arg: text, force_session: bool, exists_on_disk: bool) -> ResourceKindV1
    # SessionRef iff force_session, or (qualified_id_grammar_ok(arg) and not exists_on_disk); else BundlePath
```
Startup-light rule: `help`, `doctor`, `inspect <bundle>`, offline `t32` catalog never touch the registry or start an owner.

## 6. Transport and protocol (`protocol_v1.spl`, `transport.spl`)

Inner wire = `DebugWireV1` (`version: "debug-wire-v1"`). Broker header keys in `DaemonRequest.fields`:

| key | meaning |
|---|---|
| `broker_protocol` | `"debug-broker-v1"`; owner answers `version_unsupported` on another major |
| `request_id` | client-minted, unique; also `DaemonRequest.id` |
| `op` | `launch` `attach` `wait` `observe` `resume` `step` `close` `detach` `list` `ping` |
| `daemon` / `session` / `incarnation` | qualified identity (incarnation `0` = unknown, only legal for `ping`/`list`/`launch`) |
| `core` | T32 core / Simple thread, `""` if n/a |
| `expected_stop_gen` | required on every mutation (`resume` `step` `close`); must equal record gen |
| `after_cursor` | `wait`: exclusive output cursor |
| `timeout_ms` | `wait` deadline |
| `wire_*` | the seven `DebugWireV1` fields, prefixed |

```simple
pub struct BrokerRequestV1: header fields above + wire: DebugWireV1
pub enum BrokerStatusV1: Ok | Error | OutcomeUnknown | StaleStop | OwnerLost | VersionUnsupported
pub struct BrokerReplyV1:
    request_id: text; status: BrokerStatusV1; reason: text
    record: Option<SessionRecordV1>       # current state on Ok / StaleStop / OwnerLost
    cursor: i64; observed_at: i64         # wait/observe sample
    next_hint: text                       # exactly one `Next:` line, fully qualified
pub fn request_encode(r) -> DaemonRequest ; pub fn request_decode(d: DaemonRequest) -> Result<BrokerRequestV1, text>
pub fn reply_encode(r) -> DaemonResponse ; pub fn reply_decode(d: DaemonResponse) -> Result<BrokerReplyV1, text>
pub fn payload_digest(r: BrokerRequestV1) -> text          # over op+session+incarnation+core+expected_stop_gen+wire
```
Client (`transport.spl`): `broker_config(daemon) -> DaemonConfig`, `broker_call(cfg, req, timeout_ms) -> BrokerReplyV1` over `daemon_submit_and_wait`. A spool timeout (`DaemonResponse.status == -1`) on a **mutation** is reported as `OutcomeUnknown` — never re-submitted with a new request id; re-submitting the *same* request id is allowed and yields the recorded reply (§7).

Owner health (replaces `daemon_ensure_responsive`):
```simple
pub enum OwnerHealthV1: Live(incarnation: i64) | Unresponsive(pings_failed: i64, incarnation: i64, outstanding_sessions: i64) | Absent
pub fn broker_owner_health(cfg, pings: i64) -> OwnerHealthV1   # N pings (default 3, spaced), reads incarnation + sessions/ dir
```
The client never kills an owner. `Unresponsive` with `outstanding_sessions > 0` is reported to the user with the pid; replacement is an explicit `simple daemon restart <name>` (M3+), not automatic.

## 7. Idempotency (`dedup.spl`)

```simple
pub enum AdmitV1: Fresh | Replay(reply: BrokerReplyV1) | Conflict(reason: text)
pub struct RequestLedgerV1: entries: [LedgerEntryV1]      # (request_id, payload_digest, reply, recorded_at); bounded, oldest evicted
pub fn ledger_admit(l, req) -> AdmitV1                     # same id + same digest -> Replay ; same id + other digest -> Conflict
pub fn ledger_record(l, req, reply) -> RequestLedgerV1     # returns new ledger (immutable)
pub fn stale_stop_check(record, expected_stop_gen) -> Option<BrokerReplyV1>   # Some(StaleStop + current record) when gen != expected
```
Owner order per request: decode → version → ledger_admit → incarnation check (`OwnerLost`) → stale_stop_check → backend op → ledger_record → publish record → reply. A hardware action is executed at most once per request id.

## 8. Backend plug-in surface (`backend.spl`) — FROZEN

```simple
pub struct SessionObservationV1:        # consumed by CI-contract lane (M5) and output journal
    record: SessionRecordV1; stop_generation: i64; output_cursor: i64; observed_at: i64; detail: text
pub trait BrokerBackendV1:
    fn launch(spec: {text: text}, id: QualifiedSessionId) -> Result<SessionObservationV1, text>
    fn observe(id, core: text) -> Result<SessionObservationV1, text>
    fn resume(id, core: text, step: bool) -> Result<SessionObservationV1, text>
    fn close(id, core: text) -> Result<SessionObservationV1, text>     # default: release lease only
    fn detach(id, core: text) -> Result<SessionObservationV1, text>
```
Five ops, one observation struct. M3 (`simple`) and M4 (`t32` worker) implement it; nothing else crosses the boundary. `wait` is implemented in `owner.spl` as repeated `observe` until gen/cursor advance or deadline — backends do not implement waiting.

## 9. Cursors (`cursor.spl`)

`wait <qid> --after N [--timeout D]`: `N` exclusive; `after_cursor > current` → Err; data older than retained → reply carries `earliest_cursor` + journal path. Timeout → `Ok` with sampled record, `observed_at`, `cursor`, and hint `simple debug wait <qid> --after <cursor> --timeout 5s`. Only a confirmed stop (gen advance) prints `STOPPED`; a printed assertion line or T32 AREA line is observation.

## 10. CLI grammar

```
simple daemon list                        # registry; marks current with *
simple daemon use <name>                  # atomic publish of `current`
simple debug [--daemon NAME] --bg [--output session|file|both] <prog> [args]
simple debug wait <daemon>/<sid> --after N [--timeout 5s] [--json]
simple debug inspect <bundle-path | daemon/sid> [--stop G] [--session]
simple debug help bg | help daemon
simple t32 [--daemon NAME] sessions open ... | --session lab/t9 --core 0 status
simple t32 help bg | help daemon
```
Output: one `Next:` line, fully qualified and executable; `--json` emits one object with `argv: [..]` and `actions: [..]`. Wiring points: `src/app/cli_debug/main.spl:146` (`main`), `src/app/t32_cli/mod.spl:45-67` (dispatch), `src/app/cli/_CliMain/main_and_help.spl:841` (`debug`), `:801` (`t32`), `:946` (registry list — add `daemon`).

## 11. Acceptance scenarios (SSpec, this PR, all `@tag:in-development`)

| spec | scenario |
|---|---|
| `ids_spec` | parse/format round trip; grammar rejects `Host/d17`, `host/17`, paths; sids never recycle across counter persistence |
| `state_spec` | stop → gen+1; owner restart → Lost; close → Closed; encode/decode round trip |
| `protocol_v1_spec` | header + DebugWireV1 round trip; other major → VersionUnsupported; mutation without expected_stop_gen rejected |
| `dedup_spec` | same id+payload → Replay; same id other payload → Conflict; stale gen → StaleStop with current record; spool timeout → OutcomeUnknown |
| `selection_spec` | selection order incl. daemon mismatch; mode order incl. `CI=false`, missing-TTY-is-not-agent; inspect disambiguation both ways |
| `cursor_spec` | `--after` exclusive; timeout returns cursor+hint; AREA/assert text is not a stop |
| `help_spec` | `help bg` / `help daemon` exist for both CLIs, contain one `Next:` and qualified examples |

Shell behaviour (two agents in one workspace; launcher exits, fresh client >10 s later sees same stop; owner death → `owner_lost`, no resubmit) is specified in M3 against a real owner.
