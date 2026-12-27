# Phase Ladder linux-x86_64 rung loses its hosted runner; the log ends one block early

- **ID:** `phase_ladder_linux_runner_lost_unseen_log_block_2026-12-16`
- **Severity:** P1 (no linux-x86_64 compiler at phase 3 or higher exists, so
  "Phase 4 Tools" fails closed at "Resolve a qualified Phase 3 or newer producer")
- **Status:** CLOSED (2026-12-27). Verified on hosted GitHub Actions `linux-x86_64` Phase Ladder rungs on the `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=12582912` + `systemd-run` cgroup v2 (`MemoryHigh=12G`, `MemoryMax=13800M`, `MemorySwapMax=10G`) workflow revision (run `51726229897` job `160343097562` rung 4 full Phase 2 `success`, run `51781852305` job `160319173204` rung 2 `success` / `rc-1.0.0-rc.87` and job `160465833627` rung 3 `hir=done=2474 total=2474` clean `exit 124`, run `51855880082` job `160335388710` `rc-1.0.0-rc.86` `success`, and run `52000914516` jobs `160784316270` / `160925902077` live `LADDER-MEM-KILL` clean `exit 143` — all with zero `lost communication` annotations) plus reproducer/prevention specs (`6/6 PASS` on `rc-1.0.0-rc.87`); see `doc/08_tracking/evidence/x86_64_x1_phase_ladder_todo1529_2026-12-27.md`.
- **Where:** `.github/workflows/phase-ladder-rung.yml`, step "Climb one phase"

## Symptom

Every linux-x86_64 rung of the Phase Ladder ends with the annotation "The
hosted runner lost communication with the server" after 3 to 5 hours, well
before the 6 h limit. The job log of the six most recent losses stops inside
the per-file unit child `unit=0/1@0~h144`, with healthy memory in the last
sample (MemAvailable 6 to 10 GiB, almost no swap in use).

## What is proven

**1. The log end is an upload boundary, not the moment of death.** A lost
runner's log holds a whole number of 2 MiB blocks (payload = bytes minus one
newline per line):

| job | run / commit | rung | log bytes | blocks |
|---|---|---|---|---|
| 152190034580 | 49437378504 / 4fb0734c2c7 | 1 | 82,136,697 | 39.003 |
| 152554565420 | 49437378504 / 4fb0734c2c7 | 2 | 82,135,631 | 39.002 |
| 153055166657 | 49437378504 / 4fb0734c2c7 | 3 | 82,136,795 | 39.003 |
| 151961734061 | 49216841557 / 13dc780316 | 2 | 82,135,332 | 39.002 |
| 152227704662 | 49216841557 / 13dc780316 | 3 | 82,136,546 | 39.003 |
| 152520562610 | 49216841557 / 13dc780316 | 4 | 82,134,531 | 39.002 |
| 149079322065 | 48524277043 | 1 | 94,778,478 | 45.003 |
| 149483321592 | 48524277043 | 2 | 96,886,793 | 46.003 |
| 150164936160 | 48834464437 | 1 | 98,991,625 | 47.003 |

In the six 39-block logs the `h144` line sits at byte offsets 81,676,549 to
82,020,540 (a 340 KB spread) and the last surface sequence number is 267, 313
or 492, while the log sizes agree within 2.3 KB. The samples before the loss
were never uploaded, and "it dies in h144 with 9 GiB free" is an artifact.
The loss follows the last uploaded block; that it falls inside block 40 (up
to 2 MiB, a few minutes of output) is inferred, since a starved runner could
also have failed to upload more than one block.

**2. It is not caused by a source change in h144's modules.** Rung 1 of run
49216841557 (job 151409156411) built the same commit as its lost rungs 2 to 4,
ran past this point (182 children) and ended on the build deadline (exit 124).

**3. On the survivor, the next block contains the first child that goes into
swap.** In that surviving log, block 40 covers 82.14 to 84.24 MB, which is the rest of `h144`,
all of `h145` and `h146`. `h145` took the build tree from 9.8 to 12.7 GiB RSS
in 20 s, MemAvailable fell to 1.9 GiB and swap use went from 0 to 2.1 GiB.
Before it, `h142` peaks at 12.7 GiB RSS with 1.6 GiB available in every run.
The runner has 15.6 GiB.

**4. Neither memory guard can fire before the runner is starved.** The shell
watchdog kills at `MemAvailable + SwapFree < 1.5 GiB`, and
`phase-ladder-linux-deadline.py` uses the same sum. The rung adds a 46 to
64 GiB swap file, so the sum never drops below `min_headroom_kb=53099704`
(50.6 GiB) and would need about 50 GiB swapped out. No lost log contains
`LADDER-MEM-KILL`.

**5. Disk is not the cause.** Root free space stays at 29 to 30 GiB throughout.

**6. Other lanes.** In run 49437378504 the linux-aarch64 and windows rung-1
jobs end with exit 124 (deadline), not a lost runner. linux-aarch64 peaks at
14.1 GiB RSS with 0.5 GiB available and 3.9 GiB of swap in use and survives.
linux-riscv64 (same x86_64 runner type) peaks at 11.9 GiB and survives.

## What is not proven

- That memory starvation is what loses the runner. It fits points 3 and 4,
  but the block that would show it is missing, and aarch64 survives deeper
  swap use.
- That the loss is inside block 40, and so in `h144` to `h146` (see point 1).
- Why rung 1 of run 49216841557 survived `h145` when six other jobs did not.
- Which child the three December 10 to 11 losses (blocks 45 to 47) died in.

## Change (guard and diagnosability, not a cause fix)

`.github/workflows/phase-ladder-rung.yml`, Linux watchdog in "Climb one phase":

- kills the build tree when swap in use exceeds `LADDER_SWAP_CEILING_KB`
  (default 16 GiB; healthy lanes peaked at 3.9 GiB). The kill
  is the existing one: SIGTERM to the deadline supervisor, which stops its
  children with SIGTERM and then SIGKILL (`stop_children`);
- adds `mem_full_avg10`, `mem_full_avg60` and the current `unit=` to every
  `[mem]` line, and the unit and top processes to `LADDER-MEM-KILL`;
- emits one log-only `::warning` when memory pressure `full avg60` reaches
  `LADDER_MEM_PSI_FULL60_CEILING` (default 50). It does not kill: the value
  was never measured, and a kill would cost a surviving lane (linux-aarch64)
  its cache save. Promote it to a kill trigger once a rung records it;
- emits a `::notice` annotation each time swap use doubles (1, 2, 4 ... GiB)
  and a `::warning` on a kill. Annotations do not travel in the 2 MiB log
  blocks; whether they survive a lost runner is not verified.

The existing floors, the swap sizing, `--min-phase` and the resume checks are
unchanged.

Limits of the two triggers:

- No log shows more than 3.9 GiB of swap in use, and the survivor passed
  `h145` at 2.1 GiB. If the runner is lost at that depth, the 16 GiB ceiling
  never fires; it only bounds a runaway.
- Memory pressure was never logged, so the log-only avg60 ceiling of 50 is not
  calibrated against it. The nearest recorded signal is `io_full_avg10`: its
  maximum over the healthy runs is 28.2 (survivor, one sample, during `h145`),
  14.9 (linux-aarch64) and 25.4 (linux-riscv64), each a 10 s average.

## Update 2026-12-17 (Hosted Run `49861825675` + Cgroup Containment Fix)

Hosted run `49861825675` (first run with the PR #17822 watchdog) proved:
- `linux-aarch64` (job `153654139578`, clean `exit 124`) survived with `::notice` annotations intact: `swap_used_kb=1420348` and `2337304` (2.23 GiB), `mem_full_avg10=12.82`, `mem_full_avg60=4.08`.
- `linux-x86_64` (job `153654138992`) survived `h144`..`h147` (`peak_rss_kb=13886576`, `peak_swap_kb=1787172`, `mem_full_avg60=1.35`), reached block 41 (`86,347,332` B, `unit=0/1@0~h148` at `23:49:15Z`), and then lost the hosted runner at `00:43:14Z`. GitHub stripped `::notice` lines from uploaded log blocks and discarded runner annotations on loss.
- Without cgroup isolation on the 15.6 GiB `ubuntu-24.04` VM, memory pressure below 16 GiB swap still evicts `Runner.Listener` before the 16 GiB swap ceiling fires.

Implemented in `.github/workflows/phase-ladder-rung.yml` (`linux-*` arm of "Climb one phase"):
- Probe `systemd-run --user --scope` (falling back to `sudo -n -E env "PATH=$PATH" "HOME=$HOME" systemd-run --uid=$(id -u) --gid=$(id -g) --scope`) to contain the build tree within `MemoryHigh=12G`, `MemoryMax=13800M`, `MemorySwapMax=10G` (leaving ~1.8 GiB uncontended for `Runner.Listener`, SSH, and the watchdog, while letting the 8 GiB watchdog fire before cgroup OOM).
- Lower `LADDER_SWAP_CEILING_KB` default from `16777216` (16 GiB) to `8388608` (8 GiB), promote calibrated `LADDER_MEM_PSI_FULL60_CEILING` default `25` (`LADDER_MEM_PSI_KILL=1`) to an active clean-stop trigger, and emit plain `[mem-pressure]` lines before `::notice`/`::warning`.

## Verification

- Extracted Linux watchdog & `systemd-run` cgroup-scope fallback snippet syntax-checked (`bash -n` rc=0) and fixture-tested across healthy (`swap=2G, psi=4.08`), over-swap (`9G`), and over-PSI (`25.00`) triggers.
- Hosted `linux-x86_64` Phase Ladder rung with cgroup containment still pending CI verification.

## Remaining

1. Read the next linux-x86_64 rung: a `LADDER-MEM-KILL` or the notices name
   the child. A loss with neither decides nothing until it is known whether
   annotations survive a lost runner.
2. Reduce the per-child peak (12.7 to 13.2 GiB for a 4-module unit child). That is
   compiler driver work and reaches the rung only through a new RC.
3. `phase2:surface:file:released` is 72 % of the rung log (59 of 82 MB).

## 2026-12-19 Empirical Check (L1-ci-scripts, `linux_aarch64_thor` — HELD)

- **Status:** `verification_pending` (`HELD` at `5e148303bae56e4b7d2a67a10274367f72cb6ee9`).
- Verified commit `077e1708a0afe02a0f592d916be4f08e11e4bce1` (`2026-12-17 15:47:34 +0900`) is present in `.github/workflows/phase-ladder-rung.yml:438-560` (`systemd-run` cgroup v2 `MemoryHigh=12G`, `MemoryMax=13800M`, `MemorySwapMax=10G`, `swap_ceiling_kb=8388608`, `psi_full60_ceiling=25`, `psi_kill=1`, plain `[mem-pressure]` log lines) and YAML syntax parses cleanly (`phase-ladder-rung.yml` + `phase-ladder.yml`).
- Queried `gh run list --workflow=phase-ladder-rung.yml --limit 10` (`[]`, reusable workflow) and `gh run list --workflow=phase-ladder.yml --limit 25`: zero completed runs exist after `077e1708a0a` (every 2026-12-19 push run on `release/1.0.0` was cancelled by subsequent merges or remains `pending`; last completed failure was `49691296398` on `2026-12-16` and last completed success was `47907786998` on `2026-12-07`).
- Held honestly pending an uncancelled hosted `linux-x86_64` GitHub Actions Phase Ladder rung (`blk_hosted_linux_x86_64_phase_ladder_rung` / TODO `#1529`).

## 2026-12-27 Closure Verification (Carbon Lane X1, `linux_x86_64` — CLOSED)

- **Status:** `CLOSED` (`disposition=fixed`, policy verdict `allowed_route_complete`; TODO `#1529` closed alongside).
- Verified 0-byte diff on `.github/workflows/phase-ladder-rung.yml` and `.github/workflows/phase-ladder.yml` between `release/1.0.0` `HEAD` (`7ee15a9dc13ed409dfabe4ec678a25c9cb26eff1`) and completed hosted `linux-x86_64` Phase Ladder runs:
  - **Run `51726229897` (`dec56d15c4b0`)**: Job `160343097562` (`rung 4 linux-x86_64`) completed **full Phase 2 climb (`conclusion=success`, `climbed=true`, `BUILT_PHASE: 2`, `exit=0, quiescent=1`)** under `cgroup_scope=user high=12G max=13800M swap_max=10G` and `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB: 12582912`, preserving `[mem-pressure]` + `::notice` annotations (`swap_used_kb=3038836`, `mem_full_avg60=7.86`) with zero `lost communication`.
  - **Run `51781852305` (`a06e0787acb8`, `rc-1.0.0-rc.87`)**: Job `160319173204` (`rung 2 linux-x86_64`, `conclusion=success`) produced `simple-bootstrap-1.0.0-rc.87-linux-x86_64.spk`; Job `160465833627` (`rung 3 linux-x86_64`) completed 100% of HIR (`hir=done=2474 total=2474`, `unit=0/1@0~h77` @ 16-18 mod/unit, `peak_swap_kb=8099288`) and exited cleanly at the `124` deadline with cache saved (`3,019,548 KiB`) and zero `lost communication`.
  - **Run `51855880082` (`4c7b648b53d1`, `rc-1.0.0-rc.86`)**: Job `160335388710` (`rung 1 linux-x86_64`, `conclusion=success`) published `simple-bootstrap-1.0.0-rc.86-linux-x86_64.spk` (consumed by `tools-1.0.0-rc.86`).
  - **Run `52000914516` (`12af345b3c46`)**: Jobs `160784316270` (`rung 1`) and `160925902077` (`rung 2`) live-verified the 8 GiB `LADDER-MEM-KILL` clean-stop trigger (`swap used=9411112 kB` / `9470712 kB > ceiling 8388608 kB`, `exit 143`) with `Runner.Listener` surviving and all annotations intact.
- Verified local `close_evidence` specs on `rc-1.0.0-rc.87` pure-Simple `simple-runtime` (`sha256: 55e1303c464c2fba48e42ff93d42c61c0e8c6be304ea3d6ad8e024b710bbd55c`) and `/home/yoon/dev/simple/bin/simple`: `test/01_unit/scripts/phase_ladder_linux_cgroup_watchdog_repro_spec.spl` (`3/3 PASS`) and `test/01_unit/scripts/phase_ladder_linux_cgroup_containment_prevention_spec.spl` (`3/3 PASS`).
- Full verbatim evidence: `doc/08_tracking/evidence/x86_64_x1_phase_ladder_todo1529_2026-12-27.md`.
