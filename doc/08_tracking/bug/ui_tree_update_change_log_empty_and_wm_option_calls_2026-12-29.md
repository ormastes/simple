# Tree updates leave the UI change log empty; window manager calls methods on unopened optionals

- **Status:** open (P2)
- **Found:** 2026-12-29, while fixing optional reads in `src/lib/nogc_sync_mut/ui/session.spl`
- **Reproduce:** `simple run test/01_unit/app/ui/session_spec.spl` and
  `simple run test/01_unit/app/ui/host_wm_scene_reuse_spec.spl`

1. **Empty change log.** `UISession.update_tree` records nothing when the old
   and new tree share widget IDs. Both trees appear to read one widget store,
   so `diff_trees` (`src/lib/common/ui/diff.spl:15`, `:103`) compares the new
   widgets with themselves. Two `session_spec` cases get 0 entries: "updates
   tree and populates changelog" and "returns formatted changelog after tree
   update". Candidate fix: the dual-store diff in the same file.
2. **Unopened optionals in the window manager.** `src/app/ui.web/wm_bridge.spl:665`
   calls `root_node()` on an optional tree. With that line fixed,
   `src/app/ui.web/_HostTaskbarRuntime/mode_and_layout_helpers.spl:167` stops the
   same way. The other `get_surface` / `for_surface` reads there need checking.
3. **Theme isolation.** The `session_spec` case "resolves each tree theme without
   inheriting another session's WM material" fails with and without the
   `session.spl` fix. Cause not investigated.
