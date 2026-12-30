# A small native build needs twice the CPU time with one process per file

- **Date:** 2026-12-30
- **Status:** open
- **Severity:** Medium. Slower builds; the output is right.
- **Area:** `src/app/cli/native_build_main.spl` (file workers)

## Measurement

One compiler binary (built from `1e1dbaebd9c` plus one local commit), copied
under two names. `self_exe` in that source finds the compiler only when the file
is named `simple` (or `simple-runtime`, `simple-debug`). With another name it
finds nothing, and the build runs in one process.

Program: the JSON test program, 7 modules. `native-build --release
--entry-closure`, new cache for each build, the two names in turns, one build at
a time by this test (other work ran on the host).

| Mode | Limit | CPU time | Wall time | Peak memory of the largest process |
| --- | --- | --- | --- | --- |
| one process | 6 GB | 48, 49, 49 s | 50, 49, 50 s | 993 MB |
| one process per file, 1 worker | 6 GB | 112, 111, 115 s | 112, 111, 157 s | 941 MB |
| one process | 14 GB | 50 s | 51 s | 991 MB |

So one process per file costs 2.3 times the CPU time here. With a 14 GB limit
and 4 workers, a later compiler (`06f2ea3459c`) needed 140 s of CPU time and 89 s
of wall time. That is one run of another binary, so it is not a clean comparison.

## What changed, and what did not

PR #22420 made `self_exe` read `/proc/self/exe`. Compilers with another file name
now use one process per file too. An installed compiler is named `simple` and
used that mode before, so its speed did not change with #22420.

## Cause

Not established. The log of the build with file workers has 9 decodes of the
source inventory (22,337 rows), and the log of the other build has 2. The phase
times in the log add up to about 31 s of the 112 s, so most of the time is outside
the logged phases. Not measured: larger programs, where workers can pay off.
