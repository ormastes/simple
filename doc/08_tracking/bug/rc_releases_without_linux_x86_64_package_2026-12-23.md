# No kept RC release had a `linux-x86_64` package

- **Date:** 2026-12-23
- **Status:** OPEN
- **Severity:** P2
- **Component:** RC release cleanup of ormastes/simple
- **Found in:** CI of ormastes/simple-browser

## What happened

The CI of the split repositories downloads the newest RC compiler for
`linux-x86_64`. From 2026-12-20 to 2026-12-22 04:50 UTC it stopped in
simple-browser with

    ERROR: no attested linux-x86_64 .spk found in ormastes/simple RC releases

Seen in runs 50598259808, 50618458416, 50688744603, 50764234002 and 50971560115.
The network was not the cause: the release list was read, and no release in it
had `simple-bootstrap-*-linux-x86_64.spk` with its `.sha256`. rc.78, published
2026-12-22 06:01 UTC, was the first with one.

An RC does not always carry every platform: on 2026-12-23 rc.79 and rc.80 have
no Linux package. Only rc.78 to rc.82 exist; older RC releases and their tags are
gone. No script or workflow in this repository deletes them, so the
cleanup is done by hand or from outside. Who does it was not found out.

## Proposed rule

Do not delete an RC release while it is the newest one that carries the
`linux-x86_64` package and its `.sha256`. The same rule fits every platform that
a split repository's CI downloads. A cleanup step should look for a newer release
with the package first, and refuse to delete when there is none.
