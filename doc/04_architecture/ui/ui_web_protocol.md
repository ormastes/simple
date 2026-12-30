# ui.web Wire Protocol — v1 Specification

## 1. Purpose & Scope

This document specifies the wire-level protocol spoken between the Simple `ui.web` server and any thin adapter (browser, SimpleWeb, or Electron shell). The server is the sole authority over session, taskbar, and window-surface state; the adapter renders patches, forwards raw input, and executes host-native window commands when asked. The protocol transports `UiAccessSnapshot` (full retained-mode tree), `UIPatch` (incremental tree mutation), `WmInputEvent`, taskbar state, and host window lifecycle commands over a single WebSocket connection per session. It is entirely unrelated to the 18 routes under `/api/test/*`, which remain on `src/app/ui.test_api/handler.spl` and are bit-identical to their current form; nothing in this protocol modifies or duplicates that path.

---

## 2. Transport

### v1 — WebSocket Secure (WSS)

- TLS is terminated by the existing `rt_tls_server_create` function in `src/lib/nogc_sync_mut/io/tls_ffi.spl`. No new TLS code is introduced.
- WebSocket framing uses the existing helpers in `src/app/ui.web/ws_handler.spl`:
  - `send_ws_text` — sends a UTF-8 text frame.
  - `compute_ws_accept` — produces the RFC-6455 `Sec-WebSocket-Accept` value.
- WebSocket parsing uses the existing helpers in `src/app/ui.web/async_ws.spl`:
  - `parse_ws_event` — parses an incoming frame from the TCP byte stream.
  - `extract_field` — pulls a named field from the JSON payload.
- Frame payload in v1 is JSON (UTF-8). Binary / CBOR framing is deferred to v2.
- One logical session per WSS connection. Multiplexing multiple sessions over one connection is not supported in v1.

### v2 (roadmap only — out of scope for this document)

- Raw TCP transport for native (non-browser) adapters.
- Binary / CBOR payload framing.

---

## 3. URL Namespace

| Endpoint       | Method / Upgrade | Handler (existing or forthcoming)                          | Notes |
|----------------|------------------|------------------------------------------------------------|-------|
| `/ui/login`    | POST             | `src/app/ui.web/server.spl` (`POST /ui/login` handler)    | Issues an origin-bound bearer token. The first call of a browser presents the login secret of the start URL, `{ "capability_grant": "<secret>" }`; it works once and also sets the session cookie (`HttpOnly`, `SameSite=Strict`). With that cookie the body may be `{}`. Every ui.web server has this route. |
| `/ui/ws`       | WebSocket upgrade | `src/app/ui.web/ui_routes.spl`                            | Bearer-gated. Browser clients carry `Sec-WebSocket-Protocol: simple-ui, bearer.<url-encoded-token>`; non-browser clients may use `Authorization: Bearer <token>`. Query-token compatibility requires explicit `SIMPLE_UI_WEB_ALLOW_QUERY_TOKEN=1`. |
| `/ui/resume`   | POST             | `src/app/ui.web/ui_routes.spl`                             | Resume semantics equivalent to `resume_session` message; returns `{ "session_id": "..." }`. |
| `/api/test/*`  | (unchanged)      | `src/app/ui.test_api/handler.spl`, `PROTOCOL_VERSION=1`   | Routes and answers unchanged: all 18 remain bit-identical. In ui.web they are mounted only with --test-api and behind the session bearer; ui.web, ui.tui_web, ui.standalone and Simple Lab refuse a non-loopback Host and any Origin (403) before the handler. |

---

## 4. Handshake and Auth Sequence

```
Client                                     Server
  |                                           |
  |  POST /ui/login  { capability_grant }     |
  |------------------------------------------>|
  |  200 OK  { "token": "<bearer>" }          |
  |<------------------------------------------|
  |                                           |
  |  GET /ui/ws                               |
  |  Sec-WebSocket-Protocol: simple-ui,       |
  |    bearer.<url-encoded-token>             |
  |  OR Authorization: Bearer <token>         |
  |  Origin: https://allowed.example.com      |
  |  Upgrade: websocket                       |
  |------------------------------------------>|
  |  [server validates Origin against         |
  |   SIMPLE_UI_WEB_ALLOWED_ORIGINS,          |
  |   then calls session_token.verify(token,  |
  |   origin) — both checks BEFORE            |
  |   compute_ws_accept is called]            |
  |                                           |
  |  [on failure: HTTP 403 + close; no 101]   |
  |                                           |
  |  101 Switching Protocols                  |
  |<------------------------------------------|
  |                                           |
  |  --> hello { protocol_version, client_caps } |
  |  <-- capabilities { granted }            |
  |                                           |
  |  --> open_session { viewport }            |
  |      OR                                   |
  |  --> resume_session { session_id,         |
  |        snapshot_revision, last_sequence } |
  |                                           |
  |  <-- snapshot { ... }                     |
  |      OR patch_batch { ... }               |
  |           (depending on resume outcome)   |
```

### Auth detail

1. Client POSTs credentials to `/ui/login`. The server issues a 32-byte random token HMAC-signed over `(grant_id, origin, expiry_ms)` using the `CapabilityPolicy` grant id from `src/lib/common/security/enforcement/capability.spl`. The token is produced and verified by `src/app/ui.web/session_token.spl` (Phase 2 — new file): `issue(grant) -> Token` / `verify(token, origin) -> Result<Grant, AuthError>`.

2. Client opens WSS at `/ui/ws` carrying the bearer token in the `Authorization` header or `Sec-WebSocket-Protocol` bearer subprotocol with a valid `Origin`. The `token` query parameter is disabled by default and exists only as explicit compatibility mode when `SIMPLE_UI_WEB_ALLOW_QUERY_TOKEN=1`; if multiple sources are present, the header/subprotocol path takes precedence.

3. Server calls `origin_guard.check(headers)` (from `src/app/ui.web/origin_guard.spl`, Phase 2 — new file) against the `SIMPLE_UI_WEB_ALLOWED_ORIGINS` environment variable. If the origin is not allowlisted, the server returns HTTP 403 and closes — the RFC-6455 handshake (`compute_ws_accept`) is never reached.

4. Server calls `session_token.verify(token, origin)`. On failure, HTTP 403 and close — again, before `compute_ws_accept`.

5. On success, `compute_ws_accept` is called and the 101 response is sent.

6. The first frame sent by the client after the 101 is `hello`. The server responds with `capabilities`. The client then sends `open_session` (new session) or `resume_session` (reconnect).

---

## 5. Message Table

All message payloads are carried inside the top-level envelope defined in Section 6.

### HostWebAdapter design

`HostWebAdapter` is the design name for the thin client-side endpoint that
speaks this protocol. It is not an application runtime: Simple remains the
owner of app state, `UISession`, taskbar state, and window-surface metadata.
The adapter has five responsibilities:

1. Render `snapshot` and `patch_batch` frames into its host surface.
2. Forward host input as `input_event`, `window_cmd` or `window_gesture` frames.
3. Execute `host_window_command` frames when the host supports native windows.
4. Send native host feedback as `window_cmd` frames.
5. Report client capabilities during `hello`.

`SimpleWebAdapter` means an embedded browser/web renderer surface using this
same wire protocol, with no native BrowserWindow side effects.
`ElectronWebAdapter` means the same protocol plus Electron BrowserWindow
execution and native feedback. Browser and Electron JavaScript belongs to this
adapter layer as host bridge and renderer code; app logic must stay in Simple.

Canonical protocol constants are owned by Simple code, not by the JavaScript
adapter. `HOST_NATIVE_EVENT_SOURCE` is owned by
`src/app/ui.web/host_adapter_contract.spl` and currently has the value
`"native_event"`. `UI_SURFACE_KIND_LEGACY`, `UI_SURFACE_KIND_SIMPLE_WEB`,
`UI_SURFACE_KIND_ELECTRON`, and `UI_SURFACE_KIND_HEADLESS` are owned by
`src/lib/common/ui/window_surface_registry.spl`; dispatch code should import
those constants rather than duplicating their string values.

| Message          | Direction | Fields                                                                                   | Maps to (existing Simple type / file)                                                                                                                          |
|------------------|-----------|------------------------------------------------------------------------------------------|---------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `hello`          | C→S       | `protocol_version: u16`, `client_caps: u64` (bitset)                                    | `protocol_version` mirrors `UiAccessSnapshot.protocol_version` in `src/lib/common/ui/access.spl`; `client_caps` has no existing type — will be defined in `src/app/ui.web/session_token.spl` |
| `capabilities`   | S→C       | `granted: List<Capability>` (includes `"window_gesture"` when the server handles `window_gesture` frames)                                                              | `Capability` enum in `src/lib/common/ui/capability.spl`; `wm.js` logs an error and disables `window_gesture` sends if a server omits `"window_gesture"` during rolling restart.                                                                                                       |
| `auth`           | C→S       | `bearer_token: bytes`                                                                    | Verified by `session_token.verify` in `src/app/ui.web/session_token.spl` (Phase 2)                                                                            |
| `open_session`   | C→S       | `viewport: Rect`                                                                         | `Rect` in `src/os/services/wm/window_protocol.spl`                                                                                                            |
| `resume_session` | C→S       | `session_id: text`, `snapshot_revision: u64`, `last_sequence: i64`                      | `snapshot_revision` corresponds to `PatchStream.snapshot_revision` (`src/lib/common/ui/patch_stream.spl`, Phase 1); `last_sequence` from `UiAccessSnapshot.sequence: i64` in `src/lib/common/ui/access.spl` |
| `snapshot`       | S→C       | Full `UiAccessSnapshot` tree + `revision: u64`                                           | `UiAccessSnapshot` in `src/lib/common/ui/access.spl`; encoded by `encode_snapshot` in `src/lib/common/ui/snapshot_wire.spl` (Phase 1)                         |
| `patch_batch`    | S→C       | `PatchEnvelope { session_id, snapshot_revision: u64, from_sequence: i64, to_sequence: i64, patches: List<UIPatch> }` | `PatchEnvelope` defined in `src/lib/common/ui/patch_wire.spl` (Phase 1); each patch is a `UIPatch` variant from `src/lib/common/ui/patch.spl`                 |
| `input_event`    | C→S       | `surface_id: text`, `widget_id: text`, `event: WmInputEvent`                            | `WmInputEvent` in `src/os/services/wm/window_protocol.spl`                                                                                                    |
| `window_cmd`     | C→S       | `cmd_type: text` (one of `"create"/"close"/"focus"/"resize"/"move"/"minimize"/"maximize"/"restore"/"set_title"/"launch"`), `payload: object` | Handled by `src/app/ui.web/wm_bridge.spl`; resolves authoritative surfaces through `UISession.window_surfaces` before mutating state or routing to host runtime. |
| `window_gesture` | C→S       | `kind: text` (`"drag_begin"/"resize_begin"/"pointer_move"/"pointer_up"/"snap_preview"/"snap_apply"`), pointer `x, y`, raw `buttons`, desktop `width, height`, `gesture` (client number of the held gesture, 0 for none); begin adds `window_id_hint`, `source`, `direction` and the painted rect `win_x, win_y, win_w, win_h` (used only when the session has no rect); snap kinds add `zone`, and `snap_apply` the painted rect | Raw pointer events. Missing or zero sizes are answered with `BAD_REQUEST` and a `cancel`. A `pointer_move` with `buttons` 0 ends the gesture (lost mouseup). `src/app/ui.web/wm_gesture_route.spl` keeps the gesture per connection and commits the final rect through `WmBridge.handle_window_cmd`. |
| `window_geometry` | S→C      | `phase: text` (`"begin"/"move"/"end"/"cancel"/"preview"`), `kind`, `gesture` (echoed), `window_id_hint`, `changed` (paint the rect), `x, y, w, h`, `readout`, `snap_zone`, `snap_x, snap_y, snap_w, snap_h`, `snap_label`, `snap_hint` | Geometry to paint, computed by `src/lib/common/ui/wm_gesture.spl`. The client only applies it as styles and classes. An `electron-ipc` host must hand `window_gesture` frames to Simple and return the replies through `simpleUI.onFrame(callback)`; without it, drag, resize and snap paint nothing, and the client says so. The client keeps one `pointer_move` unanswered at a time and sends only the newest next, so every move must be answered. |
| `taskbar_model`  | S→C       | `running`, `pinned`, `tray` taskbar state                                               | Encoded from `common.ui.taskbar_model` by `src/app/ui.web/taskbar_shell.spl` and emitted by `WebRuntimeAdapter` when host taskbar runtime is enabled. |
| `host_window_command` | S→C | `action`, `window_id`, `surface_id`, `app_id`, `title`, `url`, `x`, `y`, `width`, `height` | Queued by `src/app/ui.web/taskbar_runtime.spl`; consumed by Electron-capable clients such as `src/app/ui.web/wm.js` + `tools/electron-shell/preload.js`. |
| `focus_changed`  | S→C       | `surface_id: text`, `widget_id: text`, `event: WmFocusEvent`                            | `WmFocusEvent` in `src/os/services/wm/window_protocol.spl`                                                                                                    |
| `resource_ref`   | S→C       | `surface_id: text`, `resource_id: text`, `url: text`, `etag: text`                      | No existing struct — fields will be defined as an ad-hoc record in `src/app/ui.web/web_runtime_adapter.spl` (Phase 3); `surface_id` resolves via `UiWindowSurfaceRegistry` in `src/lib/common/ui/window_surface_registry.spl` |
| `clipboard`      | both      | `op: "read"/"write"`, `mime: text`, `data: text`                                        | Gated by `ClipboardRead` / `ClipboardWrite` caps in `src/lib/common/ui/capability.spl`                                                                        |
| `ime`            | both      | `surface_id: text`, `compose_text: text`, `commit_text: text`, `cursor_pos: u32`        | Gated by `ImeCompose` cap (added in Phase 2 to `src/lib/common/ui/capability.spl`); no existing struct — will be defined in `src/app/ui.web/web_runtime_adapter.spl` |
| `ping`           | both      | `nonce: u64`                                                                             | No existing type; primitive field only                                                                                                                         |
| `pong`           | both      | `nonce: u64`                                                                             | Echo of `ping.nonce`; no existing type                                                                                                                         |
| `ack`            | C→S       | `last_applied_sequence: i64`                                                             | `sequence: i64` from `UiAccessEvent` in `src/lib/common/ui/access.spl`; drives GC in `access_store.spl`                                                       |
| `error`          | S→C       | `code: text`, `message: text`, `retry_after_ms: u64`                                    | No existing type; plain record — will be defined inline in `src/app/ui.web/web_runtime_adapter.spl`                                                            |

---

## 6. JSON Frame Encoding (v1)

Every frame is a single UTF-8 JSON object sent as a WebSocket text frame. The top-level envelope is:

```json
{
  "t": "<message_type>",
  "v": 1,
  "s": "<session_id>",
  "seq": <sequence_number_or_null>,
  "payload": { ... }
}
```

- `"t"`: message type string matching the `Message` column in Section 5.
- `"v"`: protocol version integer; always `1` in v1.
- `"s"`: session identifier string (server-assigned UUID); omitted (`null`) before `open_session` is acknowledged.
- `"seq"`: for `patch_batch`, the `from_sequence` value; for other messages `null` or omitted.
- `"payload"`: the message-specific object.

### Example 1 — `snapshot` frame

```json
{
  "t": "snapshot",
  "v": 1,
  "s": "550e8400-e29b-41d4-a716-446655440000",
  "seq": null,
  "payload": {
    "revision": 7,
    "protocol_version": 1,
    "root": {
      "surface_id": "surf-1",
      "widget_id": "root",
      "kind": "window",
      "props": {
        "title": "Terminal",
        "x": 100,
        "y": 80,
        "width": 800,
        "height": 600,
        "visible": true
      },
      "children": [
        {
          "surface_id": "surf-1",
          "widget_id": "viewport",
          "kind": "scroll_area",
          "props": {},
          "children": []
        }
      ]
    }
  }
}
```

### Example 2 — `patch_batch` frame with two patches

```json
{
  "t": "patch_batch",
  "v": 1,
  "s": "550e8400-e29b-41d4-a716-446655440000",
  "seq": 41,
  "payload": {
    "snapshot_revision": 7,
    "from_sequence": 41,
    "to_sequence": 42,
    "patches": [
      {
        "op": "update_prop",
        "id": "surf-1#root",
        "key": "title",
        "value": "Terminal — /home/user"
      },
      {
        "op": "update_layout",
        "id": "surf-1#root",
        "x": 120,
        "y": 80,
        "w": 800,
        "h": 600
      }
    ]
  }
}
```

Each patch is encoded with an `"op"` discriminator (snake_case) and a canonical `"id"` of the form `"<surface_id>#<widget_id>"`. Variants map to `PatchKind` in `src/lib/common/ui/patch.spl`: `insert_child`, `remove_child`, `replace_node`, `update_prop`, `remove_prop`, `update_layout` (fields `x`/`y`/`w`/`h`), `update_visibility`, `move_child`. `src/lib/common/ui/patch_wire.spl` is the canonical encoder.

### Example 3 — `input_event` frame

```json
{
  "t": "input_event",
  "v": 1,
  "s": "550e8400-e29b-41d4-a716-446655440000",
  "seq": null,
  "payload": {
    "surface_id": "surf-1",
    "widget_id": "viewport",
    "event": {
      "kind": "KeyDown",
      "key_code": 65,
      "modifiers": 0,
      "repeat": false
    }
  }
}
```

`event.kind` and its sub-fields are the variant names from `WmInputEvent` in `src/os/services/wm/window_protocol.spl`.

### Example 4 — `host_window_command` frame

```json
{
  "t": "host_window_command",
  "v": 1,
  "s": "550e8400-e29b-41d4-a716-446655440000",
  "seq": null,
  "payload": {
    "action": "spawn_native_window",
    "window_id": "host-window-1",
    "surface_id": "host-surface-1",
    "app_id": "examples/01_getting_started/hello_taskbar",
    "title": "Hello Taskbar",
    "url": "/wm/native_window?app_id=examples%2Fhello_taskbar&surface_id=host-surface-1&window_id=host-window-1",
    "x": 0,
    "y": 0,
    "width": 420,
    "height": 240
  }
}
```

The currently defined host actions are `spawn_native_window`, `close_native_window`, `focus_native_window`, `minimize_native_window`, `restore_native_window`, `move_native_window`, `resize_native_window`, `maximize_native_window`, `unmaximize_native_window`, and `set_native_window_title`.

### Host shell modes

`src/app/ui.web/taskbar_runtime.spl` supports three host shell modes:

| Mode | Local surface behavior | Host-native behavior |
|------|------------------------|----------------------|
| `desktop_embedded` | Launch opens an embedded SimpleWeb surface in the shell. | No Electron BrowserWindow is spawned. |
| `taskbar_only` | Launch records authoritative Simple session/taskbar state but does not open an embedded surface. | Launch queues `spawn_native_window`; later lifecycle commands queue host-native actions. |
| `headless` | Launch records authoritative session/taskbar state only. | No local surface and no host-native command are created. |

Native Electron feedback is sent back as `window_cmd` with
`payload.source = HOST_NATIVE_EVENT_SOURCE` and
`payload.window_id_hint = "<host-window-id>"`. The server treats these frames
as authoritative feedback for focus, minimize, restore, close, title, move,
resize, maximize, and unmaximize state, and must not echo them back as new
`host_window_command` frames.

Native-window dispatch is guarded by the Simple-owned
`ui_surface_kind_is_native_host` predicate in
`src/lib/common/ui/window_surface_registry.spl`, so additional native host
surface kinds can join the same contract without duplicating Electron-specific
string checks through the runtime.

### JavaScript-disabled fallback

The live v1 protocol requires a browser/Electron host bridge because browser
DOM, WebSocket, and Electron preload APIs are exposed through JavaScript in
the current implementation. With JavaScript disabled, `ui.web` may only offer
static snapshot rendering or exported HTML. Live taskbar updates, window
launches, native-window commands, input forwarding, reconnect, and patch
application are unavailable until a non-JavaScript transport is implemented.

### Host taskbar app catalog

The host taskbar runtime resolves launches through a small catalog, not through server-route hardcoding. The catalog contains the cross-platform `examples/01_getting_started/hello_taskbar` app and the built-in desktop manifests from `src/os/desktop/app_manifest.spl`. Manifest-backed apps use their manifest binary path as `app_id`, e.g. `/sys/apps/terminal`, are exposed as pinned taskbar items by default, and receive generic SimpleWeb/Electron HTML until the app provides richer host content.

Remaining work for the host WM shell backends is tracked in
[`doc/03_plan/agent_tasks/host_wm_shell_backends_remaining.md`](../03_plan/agent_tasks/host_wm_shell_backends_remaining.md).
Electron is advisory/dev-preview: unit-level state coverage exists, but a real
display-gated Electron OS smoke is not part of default CI yet.

---

## 7. Versioning

- `protocol_version` starts at `1`.
- It mirrors the `protocol_version` field of `UiAccessSnapshot` in `src/lib/common/ui/access.spl`.
- The `hello` message carries `protocol_version` from the client.
- If the client's `protocol_version` differs from the server's supported version, the server sends:

```json
{
  "t": "error",
  "v": 1,
  "s": null,
  "seq": null,
  "payload": {
    "code": "VERSION_MISMATCH",
    "message": "Server supports protocol_version 1; client sent 2.",
    "retry_after_ms": 0
  }
}
```

and closes the WebSocket connection with close code 1002 (Protocol Error). The client must not retry without a software upgrade.

---

## 8. Reconnect Semantics

The client carries `(session_id, snapshot_revision, last_sequence)` across connections. On reconnect it sends `resume_session` with these values.

### Server decision logic

```
if snapshot_revision == current_revision
   AND last_sequence >= (current_sequence - retention_window):
     send patch_batch(from_sequence = last_sequence + 1)
     # patches retrieved via access_store.query_events(session_id, from: last_sequence + 1)
     # from src/lib/common/ui/access_store.spl
else:
     send snapshot(full UiAccessSnapshot, new revision)
     # client must discard all local state and rebuild from scratch
```

- `retention_window` is a server-side configuration constant (default: last 1 000 sequences). It is not negotiated on the wire in v1.
- `access_store.query_events` is defined in `src/lib/common/ui/access_store.spl` (SQLite-backed, existing).
- The revision counter lives in `PatchStream.snapshot_revision: u64` (`src/lib/common/ui/patch_stream.spl`, Phase 1). It is bumped on any structural reset (e.g., full re-render, session recreation) but not on every patch.

### Client obligations

- Persist `(session_id, snapshot_revision, last_applied_sequence)` in durable client storage between connections.
- On receiving a fresh `snapshot`, discard the previous `snapshot_revision` and update all three persisted values.
- Send `ack { last_applied_sequence }` after applying each `patch_batch` so the server can advance its GC watermark.

---

## 9. Backpressure

- The server maintains one `BoundedChannel` per client connection, implemented in `src/app/ui.web/bounded_channel.spl` (Phase 2 — new file). Default capacity: 256 slots. Policy: drop-oldest on overflow.
- When the channel overflows, the server closes the WebSocket with close code **1013** (Try Again Later) and, if the HTTP layer is still reachable, includes a `Retry-After` hint in the close reason string.
- The accept loop itself is never stalled by a slow client: the bounded channel absorbs burst writes; overflow silently drops the oldest queued frame and inserts the new one.
- The client is responsible for:
  1. Reconnecting after a 1013 close.
  2. Sending `ack { last_applied_sequence }` frequently enough that the server can GC the patch log and reduce queue depth. A client that never sends `ack` will exhaust the retention window and force a full `snapshot` on every reconnect.
- The unbounded channels at `src/app/ui.web/async_server.spl:68-69` are replaced with `BoundedChannel` in Phase 2.

---

## 10. Security Contract (MDSOC-Preserving)

This section enumerates all security invariants enforced by the protocol. Each invariant maps to an existing or forthcoming Simple component.

**1. Origin allowlist validated pre-upgrade.**
Before `compute_ws_accept` is called, `src/app/ui.web/origin_guard.spl` (Phase 2) reads the `Origin` (and, where present, `Referer`) HTTP header and verifies it against the server-side `SIMPLE_UI_WEB_ALLOWED_ORIGINS` environment variable. Any request whose origin is absent from the allowlist receives HTTP 403; the WebSocket upgrade never proceeds. This prevents cross-origin connection injection.

**2. Bearer token HMAC-bound to grant id, origin, and expiry.**
`/ui/login` calls `session_token.issue(grant)` from `src/app/ui.web/session_token.spl` (Phase 2). The token is a 32-byte value HMAC-signed over `(grant_id || origin || expiry_ms)` where `grant_id` comes from `src/lib/common/security/enforcement/capability.spl` (existing, untouched). `session_token.verify(token, origin)` is called during the WS upgrade, after origin validation but before `compute_ws_accept`. An expired, forged, or origin-mismatched token yields HTTP 403 and no 101 response.

**3. Per-event capability re-validation.**
Every inbound `input_event` and `window_cmd` is re-validated by `capability_policy.require_for_window(wid, cap)` in `src/lib/common/ui/capability_policy.spl` (extended in Phase 2). The required capability is: `InputInject` for `input_event`, `WindowCreate` / `WindowClose` / `WindowResize` / `WindowMove` for the corresponding `window_cmd` variants. Denial produces an `error` frame sent to the client and an audit log entry via the existing audit hook in `capability_policy.spl`. No silent drops.

**4. Client-asserted `window_id` never trusted.**
The `window_id` field present in `input_event` and `window_cmd` payloads is treated as an unverified hint. The server always resolves the authoritative `WindowId` through `UiWindowSurfaceRegistry.lookup(surface_id)` in `src/lib/common/ui/window_surface_registry.spl` (existing, untouched). If the client-supplied `window_id` does not match the registry result, the request is rejected with an `error` frame.

**5. TLS required; rustls via existing infrastructure.**
WSS connections must be TLS-encrypted. TLS is handled entirely by `rt_tls_server_create(port, cert, key)` in `src/lib/nogc_sync_mut/io/tls_ffi.spl` (existing rustls wrapper, untouched). No custom TLS code is introduced. The `--tls` CLI flag (added to `src/app/ui.web/server.spl` in Phase 2) activates this path. Plain WebSocket (`ws://`) is rejected in production mode.

---

## 11. Out of Scope for v1

The following items are listed as v2 roadmap and are explicitly excluded from this specification:

- **Binary / CBOR payload framing** — v1 uses JSON exclusively. CBOR or a custom binary encoding would reduce bandwidth for large `patch_batch` payloads but requires client-side CBOR support and is deferred.
- **WebTransport, QUIC, and raw native TCP transport** — v1 uses WSS only. Native (non-browser) adapters may use raw TCP in v2, sharing the same message semantics but bypassing WebSocket framing. WebTransport / QUIC integration is a separate v2 concern.

---

## Appendix A — Symbol Index

Quick reference for all external symbols cited in this document.

| Symbol | File |
|--------|------|
| `UiAccessSnapshot`, `UiAccessNode`, `UiAccessSurface`, `UiAccessEvent`, `sequence: i64` | `src/lib/common/ui/access.spl` |
| `UIPatch`, `PatchKind` | `src/lib/common/ui/patch.spl` |
| `access_store.query_events` | `src/lib/common/ui/access_store.spl` |
| `UiWindowSurfaceRegistry.lookup` | `src/lib/common/ui/window_surface_registry.spl` |
| `Capability`, `ClipboardRead`, `ClipboardWrite` | `src/lib/common/ui/capability.spl` |
| `capability_policy.require_for_window` | `src/lib/common/ui/capability_policy.spl` |
| `WmInputEvent`, `WmCreateRequest`, `WmCloseRequest`, `WmResizeRequest`, `WmMoveRequest`, `WmFocusEvent`, `Rect`, `WindowId` | `src/os/services/wm/window_protocol.spl` |
| `compute_ws_accept`, `send_ws_text`, `escape_json_string` | `src/app/ui.web/ws_handler.spl` |
| `parse_ws_event`, `extract_field` | `src/app/ui.web/async_ws.spl` |
| `rt_tls_server_create` | `src/lib/nogc_sync_mut/io/tls_ffi.spl` |
| `CapabilityPolicy` grant id, `expiry_ms` | `src/lib/common/security/enforcement/capability.spl` |
| `PatchEnvelope`, `encode_patch`, `decode_patch` | `src/lib/common/ui/patch_wire.spl` *(Phase 1 — new)* |
| `encode_snapshot`, `decode_snapshot` | `src/lib/common/ui/snapshot_wire.spl` *(Phase 1 — new)* |
| `PatchStream`, `snapshot_revision: u64`, `patches_since` | `src/lib/common/ui/patch_stream.spl` *(Phase 1 — new)* |
| `session_token.issue`, `session_token.verify` | `src/app/ui.web/session_token.spl` *(Phase 2 — new)* |
| `origin_guard.check` | `src/app/ui.web/origin_guard.spl` *(Phase 2 — new)* |
| `BoundedChannel` | `src/app/ui.web/bounded_channel.spl` *(Phase 2 — new)* |
| `ImeCompose` cap | `src/lib/common/ui/capability.spl` *(Phase 2 — extension)* |
| `SurfaceSubscribe`, `WindowCreate`, `InputInject` caps | `src/lib/common/ui/capability.spl` *(Phase 2 — extension)* |
| `require_for_surface`, `require_for_window` helpers | `src/lib/common/ui/capability_policy.spl` *(Phase 2 — extension)* |
