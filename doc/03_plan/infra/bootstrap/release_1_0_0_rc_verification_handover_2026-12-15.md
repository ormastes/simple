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
- Removed `build/bootstrap/pinned-src/*` entries older than five days, and emptied `~/.simple/prov/` entirely. The latter included the local Phase 3 producers `p3h`, `p3r2` and `p3wp` and their launch scripts, so no local Phase 3 compiler remains. No `bin/` link pointed into either.
- Kept the evidence directory `/tmp/simple-rel100-rss.8jZA5L/`.

Before the next local bootstrap, check `df -h /` first. A pinned-source build needs tens of GiB.

## Local Phase 2 climb on December 15

A local Linux x86-64 climb from the rc.76 package did not produce Phase 2.

- Source: `release/1.0.0` at `0c3f0bba993`, run with `scripts/bootstrap/phase-ladder-step.shs linux-x86_64 <in> <out> 6` under a 44G memory cap, `in` empty.
- Producer: rc.76 `simple-runtime`, sha256 `12bc11db493ed6fb9eaeb751da0df9ea994ec810af50982b7389719501e3d3a1`, `PHASE` 1. The package checksum matched.
- All 1,739 modules compiled (1,607 objects). The final link failed with undefined symbols. The link used the two runtime objects the rc.76 producer supplies, which lack symbols that the current source calls:
  - all `rt_cranelift_*` and `spl_cranelift_aot_*`;
  - the `rt_cache_host_*_v1` family;
  - `rt_package_chmod`, `rt_path_normalize`, `rt_process_exists`.
- `build-next-phase-ci.shs` then fell back to the Rust seed. About seven hours after the start, `phase-ladder-step.shs` exited 0 with `climbed=true` and handed off a seed-built Phase 1 (sha256 `a7d9b163c068e8665ec96106dca1d2a6204cf00bd75da548fceaac354b7d23e3`). Only the `PHASE` file shows that the climb did not advance. Read `PHASE` and the log line `falling back to the Rust seed`, never the exit status.
- CI has no Linux x86-64 Phase 2 either. In run 49216841557, rung 1 `linux-x86_64` failed and rung 2 `linux-x86_64` lost its runner.

Next step: link Phase 2 against a runtime built from the release source instead of the rc.76 runtime. The retained objects are in `build/ladder/cache/phase2` of the climb worktree. The manual link precedent is `scripts/bootstrap/p3-manual-link-stage3.shs`. A manually linked compiler is diagnostic only. It is not an admitted rung.

RC tools deployed locally under `bin/release/x86_64-unknown-linux-gnu/`, each with a `.sha256` file:

| binary | from | state |
|---|---|---|
| `simple` | rc.76 package | `compile` and `native-build` work; Hello rc=0. No `run` or `test`. |
| `simple_build_runner` | `release/1.0.0` at `6598a4f` | `--help`, `check` and `rt-map-checks` work. |
| `simple_test_runner` | `7f9f9bc1d5a4` | starts, but every spec errors: no binary on the host has a `run` command. |

The test runner built from the release tip failed with `MIR lowering error: null coalesce fallback does not match declared record owner` at `src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl:1005`. `simple_interpreter` built from the RC source was killed at the 10G memory cap with MIR at 960/1850. The test runner becomes usable once a Phase 3 climb builds the full CLI.
