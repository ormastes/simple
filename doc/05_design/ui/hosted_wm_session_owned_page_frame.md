# Hosted window pages: one themed document, painted by its session

Status: step 1 is written (cb03654a6a8fb, branch `work/rel100-theme-hoststyle-20261222`) but not compiled or run. Step 2 has no code. The rest was read from the source at `3c4a7c3324a7e`; nothing was measured. Statements marked (open) must be checked first.

## Problem

A local web window has two documents.

- `BrowserSession` holds the page without the theme. It runs the scripts, the events and the CSS clock.
- `HostCompositor` wraps the page text in theme markup and CSS on every content change, and lays out, animates and paints that copy with its own clock (`simple_web_content_frame_cached_at_time`).

Visible results: theme state changes jump instead of fading; a CSS animation restarts on any content change; page scripts read unthemed positions; the caret has to be passed in through a module-level overlay; a page cannot be scrolled past 4000 px, because the compositor paints everything from the top to the scroll position and cuts that height off.

## Proposal

The session's document is the themed document, and the session produces the frame:

1. `BrowserSession.render_snapshot_since` returns the themed HTML.
2. `HostedWebContentSession.render_session` (a `SimpleWebRenderSession`; it exists, and nothing calls its `render` today) lays it out with the session's clock, animation instances, transitions, scroll offset and caret overlay, and returns Draw IR.
3. The window manager executes the Draw IR on an `Engine2dCompositorBackend` and gives the result to the compositor as a content frame.

Browser windows already use steps 2 and 3, with a worker process in between (`hosted_browser_renderer_worker.spl`, `hosted_entry.spl` "browser_raster"). The proposal runs the same steps in the window manager's process for local windows.

## Answers

**Who adds the theme.** `BrowserSession`, through `set_host_style(BrowserHostStyle)`: a style sheet, attributes for `<html>`, and attributes for the two wrapper elements (`#app`, `#wm-app-content`). `render_html_document` writes the host CSS as an ordinary first `<style>`, so a page rule wins at equal specificity, and puts the wrappers around the children of `<body>`. The window manager calls it when a session is created and for every session when the theme changes; it raises `style_revision`.

**Why the wrappers stay.** The goal of step 2 is identical pixels. The theme classes on `<body>` would change them: the translucent `--app-surface` would be painted once instead of twice, a page's `body {}` rule would lose to `.widget-panel`, `body > x` selectors would match differently, and `100vh` would no longer leave out the padding. The wrappers exist only in the serialized document. Three places translate:

- layout keys: `path:0/0/<rest>` in the painted document is `path:<rest>` in the page, and the wrappers themselves belong to `<body>`;
- the layout readback matches the children of the inner wrapper with the children of the page's `<body>`, and offsets skip the wrappers;
- animation events of a wrapper are not delivered to the page.

**Differences from today's document that remain:**

- The page's `<html>` and `<body>` attributes now apply; today they are dropped.
- The page's `<style>` elements stand in `<head>`; today they are inside the wrapper and count for `:first-child` and `:nth-child`.
- A theme with `transition` rules makes every state change in a window do a layout for the readback. The cost is to be measured before step 2.

**CPU and Vulkan.** `SimpleWebRenderSession.render` returns backend-neutral Draw IR. `Engine2dCompositorBackend.create_from_env` executes it on the selected backend, and the receipt names the backend that ran. `BrowserSession.render_to_pixels` is not suitable: it creates a renderer per call and takes no scroll offset. What is missing: the result comes back as pixels and is uploaded again when the window is presented. Today's path does that too, so this is no loss, but it is not a pure GPU path. (open) Whether one raster can serve several window sizes in turn; the browser path recreates its raster when the size changes.

**Sharing cost.** Two windows with the same page have different script state, so their documents stay separate. They can share the parsed theme stylesheet, keyed by its manifest hash; it is the largest common input (about 72 KB of widget CSS plus 20 KB per theme before composition). (open) Whether the CSS parser can keep a parsed host sheet apart from the page's rules. Raster objects can be shared by size.

**Layout reuse.** The hit-test layout (`_ensure_hit_layout`) and the separate page-height layout disappear: `render` returns `hit_index` and `max_scroll_y` for the frame that is on the screen. Hit tests then match the painted frame by construction, and hovering costs no layout of its own.

**State marks.** The `data-ui-*` attributes stay as they are and are set in the same document that is painted. Now RW-2/3 sees both the change and the theme's `transition` rule, so fades work. When RW-13's real `:hover`, `:active` and `:focus` land, the marks can be removed for sessions; the theme has both forms of each rule.

**Page scripts.** `_compute_current_layout_readback` lays out `render_html_document()`, so it returns themed positions without further work. It must also use the window's content size as viewport.

**Scrolling.** `render` takes `scroll_y` and paints only the viewport, so the 4000 px limit goes away for local windows. `position: sticky` and `100vh` also become correct, because the viewport no longer grows with the offset. The compositor keeps the offset; the session reports the range.

**SimpleOS.** `src/os/desktop` paints web surfaces through `simple_web_content_frame_cached` with the `software` backend and has no `BrowserSession`. It keeps that function unchanged. It can adopt the same frame owner later; memory for a session per window is the question there.

**Ownership in the compositor.** A window that receives an external frame becomes `HOST_CONTENT_OWNER_REMOTE_WEB`, and `hosted_entry.spl` sends input for those windows to the browser renderer registry. Local pages therefore need an owner value of their own, or their input goes to the wrong place.

## Files

| File | Frozen (`src/os`) |
|---|---|
| `src/lib/gc_async_mut/web/browser_session_runtime.spl`, `browser_session.spl` | no; also changed by RW-2/3 and RW-13 |
| `src/os/hosted/hosted_web_content_session.spl` | yes |
| `src/os/hosted/hosted_entry.spl` | yes |
| `src/os/compositor/host_compositor_core.spl`, `wm_action_lifecycle.spl` | yes |
| `src/lib/gc_async_mut/gpu/browser_engine/dom_accessors.spl`, `script/layout_readback.spl` | no |

The `src/os` part needs the same approval and forward-port to simple-os as the current changes.

## What could get slower

- **Pages with scripts that read positions.** The readback layout would include the theme CSS, in addition to the layout for painting. Reusing the frame's layout for the readback avoids the second one, but it is a later step.
- **Style changes.** Each one resolves theme and page rules together. Today that cost is in the compositor's repaint, so the sum should be similar.
- **Memory.** Each window retains nodes, styles and boxes of its last frame instead of one pixel buffer.
- **Running fades** repaint at the frame rate. `SimpleWebRenderSession` has a paint-only path for animations that need no layout.

Expected to get faster: scrolling (no layout, only the visible part), hovering, and a caret move.

## Smallest first step

`set_host_style` in `BrowserSession`, without any change under `src/os`. One native spec, `browser_session_host_style_spec.spl`:

1. `getBoundingClientRect` of a themed button equals the box in a layout of today's wrapped document.
2. Setting `data-ui-hover` through `set_ui_state_attribute` starts a transition (needs RW-2/3).
3. An empty host style leaves `render_html_document` byte-identical.
4. The painted pixels equal those of a page that has the same frame in its own markup.

Second step: one local window painted through `render_session` behind an environment switch, compared pixel by pixel with today's path in four themes and on both backends. Only when that is equal does the old path go.

## Bug records this closes

`hosted_wm_css_animation_restarts_on_any_content_change_2026-12-22`, `hosted_wm_page_js_reads_unthemed_layout_2026-12-22`, `hosted_wm_long_page_scroll_stops_at_4000px_2026-12-22`.
