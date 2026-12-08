# T32 Session Worker — Implementation Brief (Milestone 4)

Design: `design.md`. Acceptance spec (in-development, make it green):
`test/01_unit/app/mcp_t32/t32_worker_contract_spec.spl`. Already landed: W1
(`session_identity.spl`, `session_identity_spec.spl` green).

Rules for every item: TDD (the spec above is the red bar; add examples before
widening behaviour), pure Simple, no new globals beyond `session_state.spl`,
no inheritance, `<>` generics, no `== nil` on Option, lint each changed file
separately, one PR per item, base `release/1.0.0`, status `verification-pending`.

## W2 — `src/app/mcp_t32/session_worker.spl`: op binding
- `pub struct T32OpBinding: session_id: text; core: text; incarnation: i64`
- `pub fn t32_bind_op(session_id: text, core: text, owner_incarnation: i64) -> Result<T32OpBinding, text>`:
  run `t32_session_id_check`; `Stale` → `Err("owner_lost ...")`, `NotFound` → `Err("not_found ...")`;
  core must be in `session.cores` (or `""` when the session has no core list) else `Err("wrong_core: ...")`.
- Rewire `bridge_cmd_run`, `bridge_cmm_run`, `bridge_area_read` to take the binding once at entry and pass `binding.core` into history; never re-read `MCP_T32_CURRENT_CORE` after entry.
- Spec: "T32 worker op binding (W2)" green. Note the fixture session needs a 2-core registry entry; add a `t32_test_registry_seed` helper in the spec, not in src.

## W3 — lifecycle ops
- `pub enum T32WorkerOp: Select | Continue | Close | Detach | Reset | Observe`
- `pub fn t32_lifecycle_verb(op) -> text` → `core.select` / `go` / `session.close` / `session.detach` / `system.reset`/`observe`.
- `Close`: remove registry entry + history only; **no** target command. `Detach`: `SYStem.Mode NoDebug` then close. `Reset`: refuse without `confirm: true`, then `SYStem.Up`.
- `bridge_session_close` keeps its signature; add `bridge_session_detach(id)` and `bridge_session_reset(id, confirm)`; wire `sessions detach|reset` in `src/app/t32_cli/mod.spl` and `commands.spl`.

## W4 — observation classification
- `pub enum T32ObservationState: JobRunning | JobFinished | TargetHalted | ProbeDisconnected`
- `pub struct T32Observation: state; detail: text; stop_generation_delta: i64`
- `pub fn t32_observe_with_exec(op: T32WorkerOp, core: text, exec: fn(text) -> (text, i64)) -> Result<T32Observation, text>`:
  order PING → `EVAL PRACTICE.STATE()` → `EVAL STATE.RUN()`; PING rc≠0 → `ProbeDisconnected` (Ok, not Err). `Close` → detail `lease released`.
- `bridge_status_snapshot` and `bridge_cmm_run` (wait path) emit `state=<name>` kv.

## W5 — AREA cursor
- `pub fn t32_area_cursor_advance(cursor: i64, stdout: text, rc: i64) -> i64`: `rc == 0` → cursor + line count of trimmed stdout, else cursor.
- `bridge_cmm_run` / `bridge_setup_headless`: set `MCP_T32_AREA_READY = true` only if **both** `AREA.Create` and `AREA.Select` return rc 0; otherwise `Err`.
- Add `MCP_T32_AREA_CURSOR: i64` to `session_state.spl`; `bridge_area_read` returns `cursor` kv and accepts `--after N`.

## W6 — CLI flags + help (depends on broker lane landing)
- `src/app/t32_cli/mod.spl`: parse leading `--daemon NAME`, `--session <daemon>/t<sid>`, `--core N`; resolve via `app.debug_broker.selection`; `--core` feeds `t32_bind_op`.
- `simple t32 help bg|daemon` → `app.debug_broker.help` topics; `src/app/cli/_CliMain/main_and_help.spl:801` lists them.
- `worker_backend.spl`: `impl BrokerBackendV1` mapping the five ops to W3/W4 per design § 5.
- Update `doc/07_guide/app/t32/t32_cli.md` § Session Management with the new flags (W1 ID format already documented).

## Open questions (carry into PR review)
1. Broker § 8 trait: confirm `observe(id, core)` signature once `work/debug-broker-design-20261208` lands.
2. `Reset` confirmation: `--yes` flag vs refusing under agent mode entirely.
3. Should the MCP `session_open` tool (`src/app/mcp_t32/session_tools.spl`) also expose `incarnation` in its JSON reply? (Recommended: yes, additive field.)
