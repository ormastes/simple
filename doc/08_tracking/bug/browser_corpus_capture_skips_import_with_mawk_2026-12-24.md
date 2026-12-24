# The browser corpus capture tool skips an `@import` before a `url()` with mawk

- **Date:** 2026-12-24
- **Status:** CLOSED (fixed, 2026-12-24)
- **Severity:** P2
- **Component:** `scripts/tool/capture-browser-corpus.shs`, `discover`, function `css`

One `match()` searched for `url(...)|@import "..."`. mawk 1.3.4 returned a later
`url()` instead of the `@import` before it, so the imported stylesheet was not
fetched and no message said so. On the selftest fixture mawk returned position
44, busybox awk 8.

The function now calls `match()` once for each form and takes the smaller
`RSTART`.

## Measured (linux_aarch64, mawk 1.3.4 20240123, busybox awk)

| Check | Old tool | Fixed tool |
|---|---|---|
| `--selftest` with mawk | FAIL, `discover` | PASS, 40 checks |
| `--selftest` with busybox awk | PASS, 40 checks | PASS, 40 checks |
| 20,000 random lines, mawk against busybox awk | 23 differ | 0 differ |

The other patterns of `discover` that were compared (attribute value, trim,
`stylesheet`) gave no difference on the same lines. Three check scripts also use
a `match()` with a top-level alternation: `check-nil-outside-unsafe-added.shs`,
`check-unsafe-call-site-ratchet.shs` (same pattern) and
`check-no-truncated-hash-identity.shs`; so does `trace-queue-anchors.shs`. Their
patterns gave no difference on 60,000 random lines.

## Not known

Whether a stored capture misses a stylesheet for this reason. The captures of
2026-12-22 are on another machine (`store_default` of the manifest) and were not
read here. A capture made with mawk can be incomplete; one made with another awk
is not affected by this fault.
