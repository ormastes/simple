# REQ-030 100 MiB hydration example cannot finish within the spec budget (2026-12-15)

Status: OPEN (time budget, not a logic defect)

## Symptom

`test/03_system/app/scv/feature/simple_distributed_textual_databases_spec.spl`
example "should prove that it hydrates raw bytes through a digest-verified
manifest" (REQ-030, line 1087) never finished in either sweep run (2026-12-13
full run, 2026-12-14 remaining-examples probe). It is the "1 unfinished" of
the 152/156 tally.

## Root cause (measured; the dominant cost is inferred)

The example makes three pure-Simple SHA-256 passes over 100 MiB
(`setup_item2_hydration_big`, `db_evidence_inspect_file`,
`db_evidence_hydrate_file`, all through `Sha256StreamV1.update` in
`src/lib/common/crypto/sha256.spl`), then reads back and compares 100 x 1 MiB.
The full-spec log shows `[engine-demotion] reason=jit-bail:no-main-fn`, so the
spec runs on the interpreter.

Scaled probe: an untracked spec that calls the same setup, inspect and hydrate
path at N MiB. Seed `simple-local-20261205-lazyjit-beta.exe`, Windows host,
one spec process at a time:

| run | size | setup | inspect | hydrate | total wall | peak working set |
|-----|------|-------|---------|---------|------------|------------------|
| plain | 1 MiB | - | - | - | 820 s | 625 MB |
| plain | 4 MiB | 1024 s | 1033 s | 1120 s | 3195 s | 625 MB |
| `SIMPLE_JIT_SPEC_ENTRY=1` | 1 MiB | 259 s | 258 s | 282 s | 808 s | 626 MB |

Phase timings are linear, about 256-282 s per MiB per pass. That is about
4 KB/s. Peak memory was flat across 1 and 4 MiB. The probe did not run
`check_item2_hydration_big` or the 91 examples before this one, so it does
not rule out retention in those.

That SHA-256 is the dominant cost is inferred: every phase hashes once and
every phase costs the same. It was not isolated.

Neither probe log shows an engine-demotion line. So it is NOT verified which
engine ran the `SIMPLE_JIT_SPEC_ENTRY=1` run, or whether a compiled run would
be faster.

Projected cost at 100 MiB: about 77,000 s for the three passes alone. The
sweep runs with `--timeout 3600`.

The earlier sweep runs were killed by the host low-memory reaper. Other
concurrent workers probably caused that, given this path's flat 625 MB, but
the logs do not show it.

There is no incremental native SHA-256. The runtime SHA-256 entry points are
one-shot: `rt_tls13_sha256`, `rt_hash_sha256` and `rt_file_hash_sha256`.
`Sha256StreamV1` is the only streaming owner. A file hash cannot stand in for
it, because the evidence digest is domain-framed over content plus
dependencies, not over the envelope file.

## Unblock condition

Streaming SHA-256 throughput on the engine that runs specs must reach about
100x the current ~4 KB/s. Any one of these would do it:
- a compiled spec engine, once verified to engage for this spec and to be
  faster;
- an incremental native SHA-256 carrier behind `Sha256StreamV1`;
- faster interpreter loops.

Do not shrink the 100 MiB oracle. The size is the requirement.

## Reproducer method

Copy the example's setup, inspect and hydrate calls into an untracked spec.
Parameterize the content size (header bytes 13..20 are the big-endian u64
size). Print `current_time_ms()` after each phase and sample the process
working set.
