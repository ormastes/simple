# WM lane-boundary baseline is stale relative to main — 3 undetected new violations

Found while executing Lane W3 of `doc/03_plan/ui/wm_lane_boundary_ratchet_lanes.md`
(task #61 burn-down). Not caused by, or fixable within, W3's owns-list.

## What

`sh scripts/check/check-wm-lane-boundary.shs` FAILs on a pristine checkout of
main (verified at commit `826cb1bf785b602a6e16b78de660aa81b6f0ec4a` and again at
`5e03a0dd7398bb5801a066447eb8f4b9fb28534f` — identical result, no drift between
those two tips) **with no code changes from this lane applied**:

```
NEW VIOLATION src/lib/gc_async_mut/gpu/browser_engine/net/h1_client.spl:20:WML001
NEW VIOLATION src/lib/gc_async_mut/gpu/browser_engine/net/h1_client.spl:22:WML002
NEW VIOLATION src/os/services/wm/wm_host_2d_simpleos.spl:66:WML002
FAIL — 3 NEW portable-lane violation(s); 216 total over 468 file(s) scanned
```

`doc/08_tracking/wm_lane_boundary_baseline.txt` currently lists 219 entries, so
the visible count looks unchanged, but the *set* has drifted: some commit(s)
already landed on main added these 3 host-boundary violations without updating
the baseline, while (coincidentally, same count) some other 3 previously
baselined entries were independently fixed without baseline shrink. Net effect:
the gate has been silently FAILing on a plain scan of main since before this
session started, for reasons unrelated to any of the W1/W2/W3 lanes.

## Why this isn't fixed here

- `h1_client.spl` is explicitly W4's territory (`browser_engine net cluster`,
  deferred in the same plan doc — "h1_client 9" edges already expected there).
- `wm_host_2d_simpleos.spl` is not in any lane's owns-list (W1: lib timers: W2:
  wm_compare; W3: play/wm/mod.spl, common/ui, wm_codec.spl).
- Silently folding these into a regenerated baseline via `--write-baseline`
  would legitimize a real regression instead of flagging it — the ratchet
  exists specifically to catch this class of drift, not launder it.

## Repro

```
git archive 5e03a0dd7398bb5801a066447eb8f4b9fb28534f | tar -x -C /tmp/wm_check
cd /tmp/wm_check
SIMPLE_BIN=<repo>/bin/release/x86_64-unknown-linux-gnu/simple \
  sh scripts/check/check-wm-lane-boundary.shs
```

## Next step

Whoever owns `h1_client.spl` / `wm_host_2d_simpleos.spl` (or a future W4/adjacent
tranche) should either fix the 2 new host edges or add them to the baseline as a
reviewed, deliberate addition — not a silent regenerate.

## Resolution (2026-08-05, same W3 session, task #85)

Re-verified from scratch before touching anything (parallel W1/W2 lanes were
landing concurrently, so the exact set was expected to have moved since this
doc was filed):

```
sh scripts/check/check-wm-lane-boundary.shs   # against a clean tree (see note below)
NEW VIOLATION src/os/services/wm/wm_host_2d_simpleos.spl:66:WML002
FAIL — 1 NEW portable-lane violation(s); 204 total over 480 file(s) scanned
```

**h1_client.spl is no longer drifted.** Its baseline entries now read lines
21 (WML001) and 23-30 (WML002 x8) — a clean +1 shift from the 20/22 this doc
originally reported — and the live scan matches them exactly. Some commit
between this doc's filing and now (not identified further; not W3's file)
both added a line to `h1_client.spl` and correctly re-baselined it. No action
needed; W4 remains the owner of that file's actual net-boundary fix.

**wm_host_2d_simpleos.spl:66:WML002 was still live** and is the one genuine
survivor: a second raw PS/2-port extern (`rt_port_outb`, next to the
already-baselined `rt_port_inb` at line 65) landed without a baseline update.
Per the "no silent regenerate" rule above, this is added as a REVIEWED,
DELIBERATE baseline entry (see the `#`-comment immediately above that line in
`doc/08_tracking/wm_lane_boundary_baseline.txt`) rather than picked up as an
unexamined side effect of `--write-baseline`. `wm_host_2d_simpleos.spl` is
still not in any lane's owns-list; fixing the underlying code (routing the
PS/2 externs behind the WM host seam) is out of scope here and left for
whoever does own that file.

Net baseline arithmetic for this addition alone: +1 entry. Combined with W3's
own two code fixes (-2 entries, see the W3 tranche commit/report), the
baseline shrank from 205 to 204 in the same commit.

**Caveat on "confirm each stale entry is truly gone":** at the time this
investigation ran, exactly one baseline entry required addition and zero
*other* entries (besides the two W3 fixed in the same commit) were stale —
confirmed via the checker's own `fixed (not in current scan)` diagnostic
output (only surfaced by running `src/app/check/wm_lane_boundary_check.spl`
directly, since the `check-wm-lane-boundary.shs` wrapper filters those lines
out). The "3 stale/3 new, same count" coincidence described at filing time no
longer holds; the set has moved with ordinary concurrent lane activity, which
is exactly why this doc says to re-verify rather than trust a stale snapshot.

Status: **closed**.

## Resolved 2026-12-29: key without line numbers, complete record

The baseline keyed each entry `path:line:code`. On release/1.0.0 the gate reported
135 new violations. Compared by symbol with the tree of the last baseline commit
(ad3295a41d): none moved since that commit, 114 were already missing from the
record in that commit, and 21 were added after it. That record also had 49 entries
that matched nothing. Paired by file and code, at most 42 of the 114 are old
entries whose line had moved; at least 93 of the 135 are real.

An entry is now `path:code:symbol:occurrence`. Seven violations were removed: three
unused `rt_io_tcp_*` externs in `net/websocket_client.spl`, one in
`net/ws_handshake.spl`, unused `env_get` imports in `play/wm/mod.spl` and
`simple_web_html_layout_renderer_core_css_rules.spl`, and the clock import of the
latter. The other 224 are recorded, among them `sffi.host_heap` (22 files) and
`rt_host_gpu_queue_*` (12), which no earlier record listed under a line that existed.

SOSIX is not a door of this lane: it reaches files, processes, the environment and
clocks, which the lane may not need. `std.sosix.*` passed the rule unseen because
only full tier paths were checked; it is a violation now (no file used it).
