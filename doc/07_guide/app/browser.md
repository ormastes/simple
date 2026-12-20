# Simple Browser CLI (`src/app/browser/`)

Hosted `app.ui.render`-contract browser app. Renders a page through the real
DOM/CSS/layout/paint engine (`render_html_to_pixel_array`) and reports a
render receipt ("Rendered by Simple Browser engine: 64x36px, N pixels
painted") so output is provably engine-backed, not a placeholder.

## Usage

```bash
bin/simple run src/app/browser/main.spl                # text mode
bin/simple run src/app/browser/main.spl --log-mode=json # HTML-in-JSON mode
bin/simple run src/app/browser/main.spl --open         # real GUI window
bin/simple run src/app/browser/main.spl --help
```

- Default page: `simple://home` (real Hello World page). Pass a URL as the
  positional argument to override.
- Shared log options (`--log-mode`, `--progress`, ...) follow
  `std.cli.log_modes`, same as sibling apps.

## `--open` (real GUI window)

Opens a real OS window via the `GuiRenderer` winit facade
(`src/lib/nogc_sync_mut/ui/gui_renderer.spl`) and runs the interactive shell
(`src/app/browser/interactive_shell.spl`, `browser_run_interactive_shell`): it
polls window events every 16ms, repaints after each one that changes the page
or the chrome, and blocks until the window is closed.

What works in the window (verified 2026-12-09 on Windows 11, 1024x768,
interpreted seed, against a local three-page site; each repaint ~0.5s):
- Address bar: click or Ctrl+L, type, Backspace/Delete/arrows, Enter or `Go`.
  A URL typed without a scheme is loaded as `https://`.
- Link click, Back / Forward / Reload buttons, and the page shortcuts
  (Backspace or Left = Back, Right = Forward, R or F5 = Reload, Escape = stop
  a load, otherwise close the window).
- Scrolling with the wheel, Up/Down, PageUp/PageDown and Home/End, including
  pages that carry `<script>`.
- Page forms: click a text field to focus it, type, Backspace, Enter to submit;
  click a button to run its `onclick` and submit its form. While a text field
  is focused it owns the keyboard (Backspace edits, Escape leaves the field).
- The page area paints the live `BrowserSession` document
  (`render_html_document()`): external stylesheets, script-made DOM changes and
  typed field values are visible.

Known gaps (2026-12-09):
- `<img>` content is fetched but not painted: the scrolled pixel entry
  (`render_html_to_pixel_array_at_scroll`) takes no image resources.
- The OS window title keeps the start URL: `libspl_winit` exports no
  set-title entry. The address bar and status bar do update.
- A failed navigation (TLS refused, DNS) keeps the previous page and reports
  only in the status bar.
- Navigation is synchronous: no frame is presented while a page loads.
- `https://wikipedia.org` kills the process (exit 139) about a minute after
  Enter, after `rt_font_glyph_index: font handle ... is not live` errors. Cause
  not found.
- A form with `method="post"` is sent without its body
  (`pump_pending_document` passes only URL, method and headers).

Automation: `--ui-access-port=<port>` serves `/api/test/ready` and
`/api/test/ui/{snapshot,click,type,capture,quit}` on 127.0.0.1; `click` and
`type` enter at the shell, after the winit event decode.

Requirements:
- `build/sffi/libspl_winit.<so|dylib|dll>` — build with
  `scripts/build/build_spl_winit.shs`.
- A reachable display. Linux: X11/Wayland; macOS additionally needs
  `SIMPLE_GUI=1` (winit must run on the main thread).
- Headless verification: run under Xvfb (e.g. a container). Verified recipe
  (2026-08-06): Ubuntu 24.04 + `xvfb imagemagick x11-apps libxkbcommon-x11-0
  libxkbcommon0`, `Xvfb :99`, then
  `DISPLAY=:99 bin/simple run src/app/browser/main.spl --open`; window
  `"Simple Browser - simple://home"` appears in ~60s; screenshot with
  `xwd -id <win> | convert` shows real glyph pixels.

Window/render size defaults to the size `render_adapter.browser_viewport()`
returns; `SIMPLE_BROWSER_VIEWPORT=<W>x<H>` overrides it.

## Pitfall: caller-frame silent interpreter fallback

Do NOT move the `browser_engine_pixels_at(...)` call into
`gui_window.spl` (or any module importing extern-heavy modules like
`gui_renderer`): JIT lowering fails silently for that caller frame and the
ENTIRE engine call tree runs tree-walk, ~10-50x slower — a 45-60s render
stops finishing 1800s budgets, with no diagnostic. `main()` renders and
passes ready pixels into `run_browser_window_gui(url, w, h, pixels)` on
purpose. Details and isolation matrix:
`doc/08_tracking/bug/gui_window_caller_frame_silent_interp_fallback_2026-08-06.md`.

## Tests

- `test/01_unit/app/browser/browser_render_adapter_spec.spl` — pure
  dispatch/content logic (engine calls deliberately excluded: one engine
  call alone exceeds the spec runner's 10M-op budget).
- `test/02_integration/app/browser_cli_log_modes_spec.spl` — spawns the real
  CLI (`--help`, `--version`, unknown-option rejection, `--open` parse).

## Renderer sandbox (seccomp allow-list)

Check the jail with:

```bash
sh scripts/check/check-browser-renderer-sandbox-seccomp.shs
```

It builds and runs `src/runtime/test/rt_browser_renderer_seccomp_allowlist_selfcheck.c`,
which forks a child into the **real** jail via `rt_browser_renderer_sandbox_enter`
and proves both directions: allow-listed `read`/`write` on inherited pipe fds
still work, and a non-allow-listed `socket()` is killed with `SIGSYS` by
`SECCOMP_RET_KILL_PROCESS` — not merely refused with `EPERM`, which is what the
pre-2026-08-15 deny-list did. Verdict is the last stdout line; `ERROR — nothing
was checked` (exit 2) covers a kernel without seccomp/Landlock and a host
without a C compiler, and is never a pass.

Two operational notes that cost time otherwise:

- The build **requires** `-ffunction-sections -fdata-sections -Wl,--gc-sections`.
  `runtime_process.c` also defines spawn/fork paths referencing the wider
  runtime's value helpers (`rt_array_len`, `rt_string_data`, `rt_fork_*`) that a
  single-TU build does not link; the self-check never calls them, so they must be
  dead-stripped or the link fails on undefined references.
- The jail sets `RLIMIT_NOFILE=4`, so the in-jail Landlock ruleset fd only
  allocates when the worker holds fds 0..3 only. A worker holding a higher fd
  fails `sandbox_enter`.

### Namespace posture

The jail also unshares the user, network and IPC namespaces and drops to an
unprivileged identity, so the renderer loses its *route* to the network instead
of relying on every socket-creating syscall staying denied. The gate prints:

```
sandbox_namespaces=active        # netns genuinely isolated
sandbox_namespaces=unavailable   # host forbids it, reported honestly
```

`unavailable` is a legitimate result, not a failure. Ubuntu 24.04 ships
`kernel.apparmor_restrict_unprivileged_userns=1`, which permits `CLONE_NEWUSER`
but strips its capabilities so `CLONE_NEWNET` returns `EPERM`. Hard-failing
there would turn a working seccomp+Landlock jail into **no jail** on every
default Ubuntu host. Read the posture with
`rt_browser_renderer_namespaces_active()`; never infer it from a successful
`sandbox_enter()`. Only a false claim — posture `active` while
`/proc/self/ns/net` is unchanged — fails the self-check.

Ordering is load-bearing: namespaces (need `openat` + writable `/proc`) →
Landlock (no allow rules, so all writes die, including `/proc/self/uid_map`) →
seccomp (allow-list has neither `unshare` nor `openat`). PID namespace is
deliberately not unshared: `CLONE_NEWPID` only affects children created after
the unshare, and `RLIMIT_NPROC=0` means the worker cannot fork.

To see the active path, run under a permissive kernel —
`docker run --privileged` flips the same binary to `active` with the netns
identity actually moving. Default Docker and `--security-opt
apparmor=unconfined` both still report `unavailable`.

Still open (see
`doc/08_tracking/bug/browser_seccomp_denylist_and_inprocess_unjailed_2026-08-15.md`):
the in-process browsers under `src/app/browser/**` evaluate page script in the
host process without entering the jail at all. The gate proves the jail's
syscall and namespace contract, not that every browser surface uses it.

## Related

- Feature expert: `doc/00_llm_process/feature_expert/browser/skill.md`
- Sandbox system scenario: `test/03_system/browser_engine/browser_renderer_sandbox_spec.spl`
  (manual: `doc/06_spec/03_system/browser_engine/browser_renderer_sandbox_spec.md`)
- Engine internals: `doc/07_guide/ui/browser_engine_implementation.md`
- Don't confuse with `src/app/ui.browser/` (standalone winit widget-tree
  app) or `src/os/apps/simple_browser/` (baremetal).

### Worker routing (problem 3) — capability probe

Routing this app's page rendering through the jailed renderer worker needs a
worker-capable executable to re-exec. `bin/simple` is not one: the worker arg
is dispatched only by `src/os/hosted/hosted_entry.spl:285`, and importing that
into the CLI entry would pull `os.hosted.*` into the closure of every `simple`
invocation — the hub-import/startup-cost anti-pattern this repo polices.

So the executable is operator-supplied and the capability is probed:

```bash
export SIMPLE_BROWSER_RENDERER_WORKER=/path/to/worker-capable-binary
bin/simple browser --sandbox-status
```

`browser_sandbox_unavailable_reason()` distinguishes the failure modes:

| Reason | Meaning |
|---|---|
| `worker-executable-not-configured` | env knob unset |
| `worker-executable-not-found` | configured path is not on disk |
| `render-route-not-wired` | executable is fine; the code cannot route yet |

**Availability is the conjunction of both halves** — a supplied executable AND
a wired render route. Setting the env var alone does NOT make the browser claim
`jailed`; that would be the exact false claim this surface exists to prevent.

Two concrete pieces remain before `browser_sandbox_render_route_wired()` may be
flipped, and neither is a wiring detail:

1. `HostedBrowserRendererProcess.render(...)` returns a `DrawIrComposition`,
   not `[u32]`, while `browser_engine_pixels_at` owes its caller pixels — the
   app needs a rasterization step (`Engine2dCompositorBackend`) it does not
   have.
2. Only the *session* paths execute page script
   (`browser_session_pixels_at_time`, `browser_engine_animated_frames`);
   `browser_render_html_to_pixel_array` is pure parse/layout/paint. Jailing
   should target those two, not all rendering.

## Sandboxed rendering (2026-08-16)

Request the jailed renderer and point the browser at a worker-capable binary:

```bash
export SIMPLE_BROWSER_SANDBOX=1
export SIMPLE_BROWSER_RENDERER_WORKER=/path/to/worker-capable-binary
bin/simple run src/app/browser/main.spl
```

Both are required and both fail closed. Check the posture without rendering:

```bash
bin/simple run src/app/browser/main.spl --sandbox-status
```

The three refusal reasons are distinct on purpose, so you can tell configuration
from capability:

| reason | meaning |
|---|---|
| `worker-executable-not-configured` | `SIMPLE_BROWSER_RENDERER_WORKER` is unset |
| `worker-executable-not-found` | it is set but nothing is at that path |
| `render-route-not-wired` | the code cannot route (no longer the case) |

A sandbox request that cannot be honoured exits 1 rather than rendering
unjailed. If a sandboxed render fails mid-flight, `browser_engine_pixels_at`
returns an EMPTY buffer — it never silently re-renders in this process, because
that would be indistinguishable from a successful jailed render.

The worker executable must be one that dispatches the renderer worker argv
marker (as `src/os/hosted/hosted_entry.spl` does). The browser's own binary is
not one, deliberately: adding that marker to the CLI would pull `os.hosted.*`
into the startup closure of every `simple` invocation.

### Getting a jailed render (do not re-derive the handshake)

Use `os.hosted.hosted_browser_render_session` — `open` / `render_frame` /
`rasterize` / `close`. It is the only place the broker + software-raster
sequence is written, shared by `src/app/browser/sandbox_render.spl` and both
evidence functions in `src/os/hosted/hosted_browser_render_evidence.spl`.

It is a session rather than a one-shot `html -> pixels` call because the
animation evidence path keeps one worker alive across `init` -> `begin_advance`
-> poll -> a second rasterize.

If you find yourself writing `HostedBrowserRendererProcess.create(...)` next to
`Engine2dCompositorBackend.create_named(...)`, you are re-deriving it; open a
session instead. That sequence previously existed in three copies.

### The tiny browser is independent

`src/os/apps/tiny_browser/` and `src/lib/nogc_sync_mut/tiny/**` do not import
anything from this browser, the compositor, or `src/os/hosted/`. They render
through their own `TinySoftware2D`. Do not wire them together — the tiny stack's
scope explicitly excludes the full compositor and Web renderer.

## Real page loading (2026-08-16)

The app browser loads real http/https pages through the SAME engine the hosted
worker browser uses — `FetchEngine` (`net/fetch.spl`: DNS, cache, cookies,
CORS, redirects, H1, TLS). There is deliberately no second fetch
implementation; `src/app/browser/page_loader.spl` is a thin scheme-gate +
one-entry cache over it. See
`doc/04_architecture/os/one_app_host_interface_rule.md`.

```bash
bin/simple run src/app/browser/main.spl http://example.com          # text receipt
bin/simple run src/app/browser/main.spl http://example.com --open   # GUI window
```

Scheme gate (REQ-WEB-BROWSER-015, previously unenforced): http, https and
`simple://home` only. `file:`, `data:`, `javascript:` and custom schemes are
refused with a reason naming the requirement. A failed load is reported as
`(no page loaded for <url>: <reason>)` — never replaced with a fabricated
page.

Runtime honesty under the SEED interpreter: TCP externs are real, and since
2026-08-16 the `rt_tls_*` externs are real too — the interpreter delegates to
the runtime's rustls client (`interpreter_extern/net_tls_client.rs`, enabled by
the driver's `runtime-tls` feature), so `https://` performs a genuine TLS 1.3
handshake with certificate verification. Verified live: `https://example.com`
loads (559 bytes) while `https://self-signed.badssl.com` is REJECTED
("TLS connection failed") — the platform verifier really verifies. If the
runtime is built without `runtime-tls`, the stub variant refuses honestly
(`net_tls_stub.rs`); either way no fabricated success.

Measured live (seed, 2026-08-16): `http://example.com` → 559 bytes fetched,
origin document rendered by the engine (2304 pixels painted at 64x36 vs 61 for
the home page); `https://` and `file://` refuse with the exact reasons above.

Known viewport limit: the `--open` GUI window is fixed at 64x36
(`main.spl:26-27`), where a real page's text lays out off-frame and the
capture shows only the origin's background fill. Use a larger viewport via
`browser_engine_pixels_at(url, w, h)` for glyph-level evidence.

## Install from GitHub (headless `simple_browser` tool)

The tools release bundle ships the browser CLI (`src/app/browser/main.spl`) as
the `simple_browser` binary. It is backend-only by default: text and
`--log-mode=json` rendering need no window or GUI library; only `--open` loads
the winit library, which is not part of the bundle.

```bash
simple pkg tools install browser        # or: spm install browser
simple_browser https://example.com --log-mode=json
```

`browser` and `simple-browser` are download-side aliases for the
`simple_browser` binary. Only stable releases are used by default; add `--rc`,
`--beta` or `--prerelease` to install from a prerelease. A release published
before the browser was added answers `Requested tool 'simple_browser' is not in
release archive ...`; choose a newer one with `--tag` or `--version`.

Release side: `simple_browser` is in the `all` and `caret_suite_full` presets
of `scripts/release/cross-compile-platform-tools.shs`, or build it alone with
`--tools simple_browser`.
