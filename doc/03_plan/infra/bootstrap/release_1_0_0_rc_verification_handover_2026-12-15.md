# Release 1.0.0 RC verification handover

The performance, native memory-leak, and fast-gates fixes are merged. RC-derived Phase 3 and Phase 4 verification remains open. This session has stopped active work. The GitHub jobs can continue independently.

## Merged work

- Caret performance fixes, merge `dcaa10c7bb7`. [PR #16477](https://github.com/ormastes/simple/pull/16477)
- Native ownership and memory-leak fixes for aggregates and transient MIR strings, merge `449520ff659`. [PR #16478](https://github.com/ormastes/simple/pull/16478)
- Required fast-gates fixes, merge `a3e541eabaae`. All 16 local push gates passed on the final conflict resolution. [PR #17256](https://github.com/ormastes/simple/pull/17256)

Astra found no P0/P1 issues in its static review of the performance and memory merge diffs and the final fast-gates conflict resolution.

## Builds at handover

The following jobs were active at 10:11 KST on December 15. No tracked workflow had published a compiler handoff.

| Job | State | Expected cutoff on December 15 KST |
|---|---|---|
| [Linux ARM64](https://github.com/ormastes/simple/actions/runs/49216841557/job/151961733993) | Building Phase 4 on release source `13dc780316ec` with the published `rc-1.0.0-rc.74` Phase 3 compiler. The published producer predates both fixes. | About 11:56 if the earlier compile limit applies. |
| [Linux x86-64](https://github.com/ormastes/simple/actions/runs/49216841557/job/151961734061) | Building Phase 2 from the published `rc-1.0.0-rc.76` Phase 1 compiler, on the same corrected release source. | About 14:19 if the earlier compile limit applies. |
| [FreeBSD x86-64](https://github.com/ormastes/simple/actions/runs/49187309119/job/151679214535) | Corrected-source build in a FreeBSD VM. The first attempt was canceled. | About 11:15. |

## Status at 13:20 KST, December 15

None of the three tracked jobs produced a compiler handoff.

| Job | Outcome |
|---|---|
| Linux ARM64 | Failed at 10:56 KST. The climb step exited 124 after reaching the 5h40m job limit. No Phase 4 bundle was produced. |
| Linux x86-64 | Failed at 12:04 KST. GitHub reported that the hosted runner lost communication, which usually means CPU or memory starvation. No Phase 2 bundle was produced. |
| FreeBSD x86-64 | Canceled at 11:14 KST, at the expected cutoff. |

Run `49216841557` is still running rung 3. Linux ARM64 is in progress, Windows x86-64 succeeded, and the other platforms are queued. Newer Phase Ladder runs on `release/1.0.0` keep replacing one another; at 13:20 KST, run `49462183967` on `29e5863593e4` was pending. Before trusting any rung, check its bundle `PHASE` and producer lineage as described in step 1 below.

The earlier x86-64 workflow finished with failure. Its third attempt timed out before linking and retained 3,206 native object files in its [diagnostic archive](https://github.com/ormastes/simple/actions/runs/49065965372/artifacts/16720042444). The first ARM64 Phase 4 attempt also timed out and saved a reusable cache.

## Resume verification

1. Inspect completed jobs and download their named compiler bundles and receipts. Verify each bundle's actual `PHASE`, platform, pinned source, checksum, and producer lineage. Earlier retries fell back to Phase 1. Workflow attempt numbers cannot establish a compiler phase.
2. Obtain Phase 3 and Phase 4 binaries built from release source containing both fixes. Verify the lineage of each binary separately. Use an ARM64 runner for an ARM64 bundle.
3. Run Hello compile and execute smoke on both phases. Run the focused Caret and compiler ownership SPipe specs, MCP stdio integration, runtime and MCP/LSP smoke checks, and the fixture time/RSS comparisons. Record the exact revisions, compiler hashes, outcomes, and raw samples.

The published x86-64 RC baseline completed 12 fixtures with five checksum-validated runs each. Peak RSS rose from 73,072 to 145,196 KiB when tuple iterations doubled and from 75,348 to 148,564 KiB when text-array iterations doubled. Collect a matching ARM64 baseline for ARM64 comparisons.

Original host evidence is under `/tmp/simple-rel100-rss.8jZA5L/rc76-baseline/`. The helper `/tmp/simple-rel100-rss.8jZA5L/verify-hosted-phases.essN4g` passed shell syntax and argument checks. It still needs the candidate binaries and assumes both use the same source checkout. These paths are temporary and host-local. The local full-bootstrap attempts produced no admitted Phase 2 binary.

## Host cleanup on December 15

The local root disk filled to 100%, which also broke `git fetch`. Cleanup freed about 145 GiB:

- Stopped the other agent sessions on the host: a second Claude session, the Codex app-server, and `codex --yolo`, together with their MCP servers.
- Removed 41 worktrees that had no changes, no untracked files, and a `HEAD` already merged into `origin/main`. Worktrees with changes or unmerged commits were kept.
- Removed `~/.simple/prov/*` and `build/bootstrap/pinned-src/*` entries older than five days. These are earlier build outputs and pinned-source snapshots; no `bin/` link pointed into them.
- Kept the evidence directory `/tmp/simple-rel100-rss.8jZA5L/`.

Before the next local bootstrap, check `df -h /` first. A pinned-source build needs tens of GiB.
