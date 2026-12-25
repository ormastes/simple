# Web/GUI handover, 2026-12-25

For whoever continues the web/GUI work on another host. State at about 15:00 KST.

**Before leaving the old host:** the branches under "Open work" had not been pushed
when this was written. Check with `git ls-remote origin 'refs/heads/work/*'`. A branch
that is missing there exists only on the old host (worktrees `C:/dev/wt-*`).

## Goal

1. One web engine and one 2D renderer, without duplicates, giving consistent results.
2. The browser opens the top 100 sites: rendering, CSS, JS animation, page and browser
   GUI events, performance and memory of HTML, JS and DOM.
3. Simple 2D and web rendering on CPU, scalar and SIMD, with good performance.
4. The window manager on the host: looks, events inside windows, animation.
5. The window manager on SimpleOS under QEMU: events, rendering, performance.

## Rules from the owner

- An independent Fable review of the exact sha comes before every landing. Land once approved.
- Land in the owning repo, rebased on its tip: `src/app/browser/**` in simple-browser
  `main`; `src/os/**` and `examples/09_embedded/simple_os/**` in simple-os `main`;
  `src/lib/**` and `src/app/ui.web/**` in simple `release/1.0.0`.
- Window and GUI logic is written in Simple. `wm.js` only forwards raw events and runs animation.
- No draft PRs, no force-push, no `--no-verify`. Failing checks never land.
- Fix large slowdowns; filing them is not enough.
- The web page corpus stays outside git, with a hash manifest.

## Landed on release/1.0.0 on Dec 24-25

| PR | Change |
|---|---|
| #20524 | Faster gate checks |
| #20549 | `bytes_to_string` public |
| #20550 | Web animations |
| #20551 | Window manager gestures |
| #20574 | Warning that names release functions a freestanding link fabricates |
| #20593 | Version gate for the carbon library packs fails closed |
| #20621 | Window manager pointer caches |

## Test binary

The Dec 5 seed is too old. Since 1c6f8c79fc3 it fails every browser/JS spec with
`'Undefined' on Dict`, although release is fine. The cause is a self-import that
`resolve_module_path_for_importer` fixes in newer seeds. With a Dec 23 seed, release
21f717c4bd5 passed the four animation specs (29/29, 18/18, 8/8, 26/26). Build a seed from
current release, and compare base and head with the same seed.

    SIMPLE_LIB=src SIMPLE_TIMEOUT_SECONDS=2700 <seed> test <spec>

## Open work

None of these has a Fable approval for its current sha, so none may land yet. Branches are
in the simple repo unless noted.

### Ready for review

| Branch | Sha | State |
|---|---|---|
| `work/js-runtime-clone-isolation-20261224` | b90283caa0c | Stops one browser session's changes leaking into another. Targeted specs pass, 18 push gates pass. The 171-spec head/base comparison was stopped before it finished. Blocks observers and user scroll. |
| `work/wm-restore-faults-20261224` | 822124d909c | Window restore and drag faults. 9 spec files and 18 gates pass, drag and snap checked in Edge. Restore, peek and connection close not tested in a browser. An earlier version was blocked; that blocker is reported fixed, not confirmed by review. |
| `work/ui-session-single-owner-20261223` | e321d344f8e | One owner thread per UI session. Specs and 18 gates pass; one `server_native_window_test` case also fails on release. Not run: real TLS, native binary. Last verdict was FIX FIRST on fb81df6cd34. |
| `work/ui-changelog-keyed-diff-20261224` | dbe6e514b5c | Change events by widget id. 18 gates pass; 10 of 37 spec files fail, and the same ones fail on the base. Check first: `src/lib/nogc_sync_mut/ui/session.spl:821` calls `surfaces.update_tree` without touching the outline; a replaced root that keeps its child ids may also report a wrong `move`. |
| `work/js-plain-object-array-methods-20261223` | a682bb91721 | JS object keys and array methods. Final report still missing. |
| simple-browser `work/subresource-pump-end-20261225` | 76617a4537d | Page loads failed when the download queue ran empty. The reviewer found the diagnosis and fix right by reading, but ran no specs. Rerun `browser_shell_page_interaction` and `browser_navigation_bookmark` on commit and parent. |

### Needs fixes first

- **Single web painter**, `work/web-renderer-single-painter-20261223` (reviewed: 5f7ea4197ce;
  now 5c1042c0fac plus uncommitted work). FIX FIRST: a frame with missing commands reaches
  screenshots and scores unmarked. Consumers check only `pixels.len()`:
  `src/app/wm_compare/simple_html_capture_worker.spl:115`,
  `src/app/wm_compare/site_corpus_compat.spl:331,764,781`, `browser_renderer.spl:177-189`,
  `src/os/compositor/wm_glass_theme_evidence.spl:176-181` (simple-os). Smaller points: dead code
  in `web_render_api.spl:513-519,1236`; a quote does not end an inline font list in
  `text_painter.spl:117-130`; pixel differences between the two painters are not classified.
- **CPU text step 1**, `work/cpu-2d-text-style-20261225` (reviewed: a27385718f3; now
  d381b771c19, wip). FIX FIRST: two specs broke on changed helper signatures
  (`window_scene_draw_ir_spec.spl:149`, `engine2d_blurred_text_shadow_lifecycle_spec.spl:36`);
  `draw_ir_adv.spl:3579` copied the style of every non-text command and never freed it. Needs
  a memory spec with mixed rect and text commands.
- **DOM observers**, `work/dom-mutation-intersection-observer-20261222` (blocked: 4e18c520ce0;
  now 8a9da1a7fd9). Four blockers: a dropped record comes back; an enumerable `__simple_watch`
  on style gives the wrong target; a registration moves to another element; a self-triggering
  callback never ends. Fixes and spec cases are written, results not confirmed. Lands after
  session isolation.
- **SimpleOS release functions**, simple-os `work/kernel-release-functions-20261224`
  (reviewed: e5fbbb8; now acbdf090). FIX FIRST: a build knob for `SIMPLEOS_HEAP_CHECK`; link map
  evidence for `rt_install_idt` and `simpleos_ap_entry64`; `rt_option_release_local` with a wide
  payload; `rt_string_replace` must return a fresh string; test gaps, 106 against 110 MB, and a
  run of 40 or more repaints. State of each point not confirmed.
- **Window manager page cannot connect on release.** Not started; most important for goal 4.
  1. `run_web_with_access_store` is private, so `backend_entry_web.spl` does not start.
  2. Content-Length uses `body.len()` (characters), so the page is cut inside its last script.
     Use `byte_len()`.
  3. The WebSocket then gets 403 and `/ui/login` 429; cause unknown. Do not weaken
     authentication, the origin check or the rate limit.

### After those

| Branch | Sha | Note |
|---|---|---|
| `work/cpu-2d-font-plan-20261224` | 14a02cc7bed | Rounds and gates open |
| `work/cpu-2d-glyph-patch-20261224` | 0cc7f3ae93f | Earlier version 457e1da56d5; rounds and gates open |
| `work/browser-user-scroll-20261224` | 21ca3fba872 | Conflicts in `browser_session_runtime.spl`; second half is simple-browser 7b78d3a |
| `work/dom-moved-element-identity-20261223` | b2be58f035c | Failing cases written; same conflict |
| `work/browser-image-budget-20261224` | 0602eeac8c0 | Rebase and test |
| `work/browser-render-defects-20261222` | 3b273a0d867 | Drop copies of the isolation and image commits; finish CSS |
| `work/web-paint-affine-20261223` | 4903efd4457 | Wip transform layer, one uncommitted spec; drop animation copies landed in #20550 |
| `work/corpus-capture-hardening-20261224` | b4b785c4fab | Rebase and test |
| `work/wm-arrange-module-20261224` | 8811cacfaa5 | Window arranging |
| `work/wm-arrange-wiring-20261224` | d1610b90a9c | Has uncommitted work; rebased on window restore |
| `work/wm-switcher-20261224` | ac76ca7b1ea | Window switcher |
| `work/wm-frame-memory-20261224` | 7bd910176eb | Less memory per web frame |
| `work/carbon-selftest-fixture-20261224` | 8d18036480e | Rebase, gates, review |
| `work/block-end-release-experiment-20261224` | 5664bed61c3 | Experiment, see decisions |
| simple-os `work/wm-frame-pixels-20261224` | 3f596bfe124 | Conflicts in `desktop/shell.spl`; check whether main already covers it |

Do not land `work/ui-option-nil-readers-20261224` (no bug found) or
`work/ui-changelog-adapter-bugs-20261224` (superseded).

## Also open

- Fable re-check of about 30 older PRs that landed with only an Opus review: started, result
  not collected.
- Top-100 sites: only five sites are archived. Rendering, CSS, animation and memory checks across
  100 sites have not been done.
- The SimpleOS window manager run under QEMU with real firmware, after the release functions.
- `check-text-len-unit-mix.shs` lines 434-436: use `rm -f`, no shortcut for paths containing
  `//`, and handle CRLF imports.

## Decisions for the owner

1. Delete the Wikipedia archive and keep the other four as private test copies? Which sites make
   up the 100, and may new captures be made?
2. Should native builds release arrays and strings at block end by default? Suggestion: wait for
   the experiment.

## Suggested order

Session isolation, WM page connection, window restore, painter, UI single owner, UI changelog,
observers, CPU text, then the rest. On the old host one landing took 1.5 to 2.5 hours, mostly in
the version check.

## Only on the old host

`C:/dev/keep`: per-lane notes (`handover/notes`), landing scripts, test seeds, review logs, and the
corpus archives (never commit them; the repo is public).

## Final state after all lanes stopped (replaces older entries above)

All worktrees were reported committed. None of the branches had been pushed.

- **Session isolation b90283caa0c:** not ready. 70 of 171 specs ran on head: 58 pass, 12 fail
  (38 cases); none ran on the base. Run those 12 on the base first, starting with
  `browser_session_controls_spec`. The review stopped a third of the way, no must-fix so far; with
  the fix undone the isolation spec fails 2 of 2.
- **Observers 8a9da1a7fd9:** 33/33 and 18/18 pass. Blocker 4 is only partly fixed: a callback that
  writes through a Promise still did not finish in 2400 s.
- **JS object keys a682bb91721:** not ready. Own spec 12/12. 33 of 103 regression specs ran, 6 not
  clean; check `js_string_code_unit_engine_spec` (12/13) first. An earlier version was blocked.
- **Painter 45c352508ff (wip):** most of the incomplete-frame fix is in, no spec or gate has run.
- **CPU text d381b771c19 (wip):** the style copy is fixed, but 1 of 5 new memory cases fails, and
  the two updated specs have not run.
- **SimpleOS release functions 7dcc4710 (wip):** never built. By reading, it cannot compile: main now
  has its own `rt_free`. It would also free shared enum objects with payload 1. Last version that
  booted: 473d20ef, branch `work/kernel-release-functions-473d20ef`. The rebased pair ran out of heap
  after 24 repaints.
- **Window arranging 7c8c14c6bb2 (wip):** 118 spec examples pass; gates and Edge not run.
- **Transform layer 95d1653edc7 (wip):** nothing run.
- **WM page 403/429, by reading only:** the page never sends the login grant from its meta tag, so
  login is refused and the socket opens with `bearer.null`. Fix the page, not the server checks.
  e321d344f8e already fixes the private entry function.
- **Stack overflow in the pen-origin spec (3ec49a5bb15):** `runtime_process_owned.c:7500` passes
  `_SIMPLE_STACK_SET` to the child, which then runs on a 1 MiB stack. No bug row filed yet.
- **Fable re-check:** 3 of 30 PRs checked (#18658, #18470, #18629), all OK by reading.
