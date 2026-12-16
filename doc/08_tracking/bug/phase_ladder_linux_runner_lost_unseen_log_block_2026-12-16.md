# Phase Ladder linux-x86_64 rung loses its hosted runner; the log ends one block early

- **ID:** `phase_ladder_linux_runner_lost_unseen_log_block_2026-12-16`
- **Severity:** P1 (no linux-x86_64 compiler at phase 3 or higher exists, so
  "Phase 4 Tools" fails closed at "Resolve a qualified Phase 3 or newer producer")
- **Status:** open. A guard and diagnostics are proposed; the cause of the loss
  is not proven and no rung has run with the change yet.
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

## Verification

- The watchdog loop extracted from the workflow and run locally: no kill at
  defaults (with and without `/proc/pressure/memory`), kill on each new
  trigger, one notice for a 3 GiB swap fixture.
- Not run on a hosted runner.

## Remaining

1. Read the next linux-x86_64 rung: a `LADDER-MEM-KILL` or the notices name
   the child. A loss with neither decides nothing until it is known whether
   annotations survive a lost runner.
2. Reduce the per-child peak (12.7 to 13.2 GiB for a 4-module unit child). That is
   compiler driver work and reaches the rung only through a new RC.
3. `phase2:surface:file:released` is 72 % of the rung log (59 of 82 MB).
