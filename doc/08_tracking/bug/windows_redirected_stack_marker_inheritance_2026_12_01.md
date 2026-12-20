# Windows redirected child inherits a process-local stack marker

- **Status:** verification_pending (P1) — source fix retained; fresh admitted Windows run required

The Windows redirected-process owner snapshots the parent environment and constructs an explicit child environment. It previously retained `_SIMPLE_STACK_SET`, although the admitted P1 producer uses this marker to decide whether the current process has already created its 64MiB stack thread. The Rust test child launcher already excludes the same marker. The pure-Simple owner now excludes its lowercase key in the existing case-insensitive copied-environment filter. Parent environment and public APIs are unchanged.

The focused Windows-only diagnostic uses three actual redirected WindowsPowerShell children for canonical nonempty, mixed-case, and explicitly empty marker inputs. Each requires actual marker presence in the isolated parent, marker absence by case-insensitive child key enumeration, an unrelated control value preserved, and exact parent restoration before final assertions. Failure to represent an empty-present input is a setup failure, never a passing absence test. All three cases passed once: actual exit 0, declared/executed/passed 3, failed/skipped/blocked/dropped 0. The bounded controller completed in 11.75 seconds without deadline or resource stop. Sampled maximum owned RSS was 212MiB; source HEAD, entry and provider pins remained unchanged. These are sampled resource observations, not a measured lifetime peak.

The historical frozen receipt 21 terminated with 0xC00000FD and no case verdicts. Its environment and failing stack frame were not captured. This inheritance defect is concrete source evidence, but its role in that old crash remains unknown. The producer PE main-thread stack reserve is 1MiB and its intended fresh Simple thread is 64MiB; this regression does not measure actual child stack allocation or qualify the old failing test. No Rust/C changes or old scenario retries are included.

## 2026-12-12 release triage

At `f1f140c9d10f7869ea0319ec546342290248229c`, the owning shard was still
literal `open` after its previous fixing claim was released by the reaper on
2026-12-11. The current owner source still excludes `_simple_stack_set`
using a lowercase key match, and the exact
`test/02_integration/lib/io/windows_redirected_stack_marker_spec.spl` remains
present with three actual-child cases and parent-restoration checks.
The previously recorded 3/3 diagnostic is historical report/shard evidence;
its external build directory and source pin were not available locally for
independent requalification. There is no admitted Windows self-hosted CLI
on this host. No new product test was run.

Route to `verification_pending`, not fresh implementation and not terminal
closure. Resume by running that exact spec on a source-matched admitted
Windows self-hosted test runner in an isolated process: three declared and
executed cases, actual child completion and marker/control assertions, no
skip/drop/block, exact parent restoration; record the runtime digest, source
pin, command, exit and log. A fresh failure returns to fixing. The old
0xC00000FD receipt has no known causal link to this defect; do not close or
qualify the historical stack-overflow scenario by this marker check alone.
Astra independently reviewed the disposition and the prior released claim.
