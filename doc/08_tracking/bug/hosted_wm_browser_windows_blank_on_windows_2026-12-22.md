# hosted_wm_browser_windows_blank_on_windows_2026-12-22

**Status:** OPEN (P2)

Browser windows of the hosted window manager have no page on Windows: the sandboxed renderer cannot be started.

A window with app id `browser` gets its page from a sandboxed renderer process. On Windows `rt_browser_renderer_spawn_sandboxed` is a stub that returns -1, so the renderer never starts and the window content stays blank. Local web windows (every other app id) are painted in the window manager's own process and are not affected.

Code: `src/runtime/runtime_process.c:1807`.

## Reproduction

On Windows, start the hosted window manager and open a browser window. Expected: the page. Actual: window chrome without a page. Found by reading the source; not yet observed in a running window manager.

## Notes

Needed: a Windows implementation of the sandboxed spawn (restricted token or AppContainer, job object, only the inherited pipe handles). Starting the renderer without the sandbox is not an acceptable workaround.

`SIMPLE_HOSTED_WM_SCENE_PATH` refuses scene files with app id `browser`, so evidence runs cannot mistake the blank page for a result.

Shard: `db/hosted_wm_browser_windows_blank_on_windows_2026-12-22.sdn`.
