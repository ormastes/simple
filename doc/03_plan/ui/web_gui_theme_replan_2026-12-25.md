# Replan of the web/GUI and four-theme handovers, 2026-12-25

Covers `doc/03_plan/ui/web_gui_handover_2026-12-25.md` and `doc/08_tracking/handover/theme_four_config_handover_2026-12-25.md`, on a
new Linux x86_64 host. Every point was checked against `release/1.0.0` first. The handovers stay the reference for each lane's details.

## The unlanded work is not on GitHub

None of the 28 branches named in the web handover is on a remote of simple, simple-browser or simple-os. 71 commits named in the two
handovers are not in a clone after a fetch of all branches, and GitHub does not know the 22 of them it was asked for. By the handovers they are on the old Windows
host.
Until someone with that host does the following, these lanes cannot go on:

1. Push the `work/*` branches of the `C:/dev/wt-*` worktrees, for all three repositories.
2. Copy the `handover-20261225` folder to the new host. Its `private` folder must not be pushed or described in public.

Do not write these lanes again from the descriptions; most are large and partly tested.

## Done on this host

| Point | Result |
|---|---|
| Window manager page cannot connect | Fixed in #20672. The entry function was private, as the handover says. The login and page length points were already fixed by #20631. A second cause was new: the page opened two WebSockets against a server that serves one connection at a time. |
| Content-Length counts characters | One place was left, the `/ui/*` JSON answers: #20664 |
| `css_liquid_theme_e2e_spec` red (4 issues in the aqua shape file) | Fixed in #20670 |
| `web_wm_modern_shell` red, no fault record | Recorded in #20670. 699 single checks fail, not 61. The four new themes have no rules for the launcher, dock, HUD and quality surfaces. |
| Stack overflow through `_SIMPLE_STACK_SET` | Confirmed by reading, recorded in #20670. The fix needs a Windows host. |
| `check-text-len-unit-mix.shs`, three points | Two were real and are fixed in #20675: imports with an empty path segment, and CRLF. The empty file after a failed `git show` causes no wrong result and saves repeated git calls; it stays. |
| simple-browser `subresource-pump-end` | Does not occur on main `00b7629`: `browser_shell_page_interaction` 4 of 4, `browser_navigation_bookmark` 11 of 11, `browser_subresource_pump` 8 of 8. The likely cause was an older compiler that let `break` inside a `match` value return nil. Check the old branch against this before landing it. |

A pull request number says where the change is, not that it is merged; see the pull request.

## Can start now

1. **Shared server:** serve several connections and close finished ones (`shared_wm_server_answers_one_connection_at_a_time_2026-12-25`).
   It touches `server.spl`, as `work/ui-session-single-owner-20261223` does. Look at that branch first if it has arrived.
2. **Native build** of the web window manager entry (`web_wm_entry_native_build_fails_2026-12-25`); needs a self-hosted compiler.
3. **Styling of the window manager's own surfaces** under the four themes. It needs a look by the owner, like the themes themselves.

## Order once the branches arrive

1. Web: session isolation, window restore, painter, UI single owner, UI changelog, observers, CPU text, then the rest.
2. Theme: solve the two animation engines conflict first, then caret, renderer, glass, layout, host window
   manager. Caret must be in before the renderer lands.
3. By the files the handovers name, the theme renderer meets the painter in `browser_engine/` and the CPU text lane in
   `draw_ir_adv.spl`. Land one, then rebase the other.
4. `e321d344f8e` also makes the entry function public. Expect a one-line conflict with #20672; keep the `@allow` line.

## Target branches

simple: `release/1.0.0`. simple-browser and simple-os: `main`, as the ownership policy and the handover say. simple-os has no
`release/1.0.0`. The one in simple-browser is from 2026-12-20: 63 commits behind `main` and one ahead. One
exception: the theme work may change `src/os`, `examples/09_embedded/simple_os` and `src/app/browser` in simple, with the
`Allow-Frozen-Legacy-Update` trailer and a forward port.

## Decisions for the owner

The questions at the end of both handovers are all still open. The first ones that hold up work: how the final theme look is judged, when
the window manager tests may cover the whole screen, and how the item in the `private` folder is to be published.

## Test binary

A seed built from the release tip in its own worktree works:

    cd src/compiler_rust && cargo build --profile bootstrap -p simple-driver
    SIMPLE_LIB=src SIMPLE_TIMEOUT_SECONDS=1200 <seed> test <spec>

At `39e25c2827`, 14 of the 63 specs that use the web UI code failed before any change. Compare base and head with one seed.
