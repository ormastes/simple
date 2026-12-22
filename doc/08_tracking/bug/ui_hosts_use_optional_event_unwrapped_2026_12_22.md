# UI hosts match an optional event without unwrapping it

- **Status:** four hosts changed on `work/rel100-theme-bridge-20261222`, verification pending; further places open (P1)
- **Found:** 2026-12-22, bridge lane, after `src/app/ui.electron/app.spl` ended on its first event as a native program
- **Cause:** `native_match_on_optional_enum_takes_wrong_branch_2026_12_22.md`: in a native build a match on `UIEvent?` never
  takes a pattern of `UIEvent`

## Changed here

Each place read `val event = <optional event>`, checked it, and then matched or passed on `event`. Each unwraps it now,
as `ui.electron/app.spl` does since `a672a98d83cc3`.

| Host | Place | Event comes from |
|---|---|---|
| Tauri | `src/app/ui.tauri/app.spl`, event loop | stdin |
| web server | `src/app/ui.web/server.spl`, WebSocket loop | `parse_ws_event` |
| async web server | `src/app/ui.web/async_ws.spl`, `start_ws_reader` | `parse_ws_event` |
| TUI web server | `src/app/ui.tui_web/server.spl`, WebSocket loop | `_parse_ws_event` |

## Repro

The fault itself has a native repro in the compiler record. For these four hosts nothing was run, neither before nor
after the change: none of them builds as a native windows-gnu program with rc.71.

- `ui.web/server.spl`: about 840 files in its closure; the build reached the 8 GB cap of the lane.
- `ui.tui_web/server.spl`: `src/app/ui.test_api/handler.spl:284` (`.unwrap()` on the result of `to_int()`) fails in the
  MIR lowering.
- `ui.web/async_ws.spl`: the runtime for windows-gnu lacks `rt_ws_mask_bytes` and the `rt_tls_*` functions at link time.
- `ui.tauri/app.spl`: `std.sffi.cli` needs `rt_cli_*`, `rt_compile_to_native*`, `rt_thread_join`, `rt_thread_yield` and
  `rt_value_is_nil`, which that runtime lacks too.

The change is the one that was run natively in `ui.electron/app.spl`, red and green, in `electron_app_run_test.js`.

## Same form, not changed

Found by reading, none was run.

- `src/app/ui.electron/main.spl`, wait for the file dialog: the result of the dialog would not be recognised.
- `src/app/ui.ipc/async_handler.spl`: a Quit from the pipe would not end the reader.
- `src/app/ui.none/app.spl`: passes the optional event to `is_quit_event` and `dispatch`.
- `src/app/ui_shared_mdi/main.spl`: Quit would not be recognised; the loop also spins when stdin is closed.
- `src/app/ui_showcase/hosts/host_wm.spl`, `poll_input`: matches `HostInputEvent?`, so a resize would not reach the size.
- `src/lib/nogc_sync_mut/ui/session.spl`, `dispatch_semantic_command`: passes `UIEvent?` to `dispatch`.
- `src/app/ui.web/async_server.spl`, `process_events`: `msg as UIEvent` on an optional value from the channel.

## To close

Either the compiler record is fixed and verified natively, which covers all places, or the places above get the same
change. The four hosts above still need a native run, on a target where they build.
