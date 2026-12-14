# REQ-030 100 MiB hydration example cannot finish on the interpreter (2026-12-15)

Status: OPEN (time budget, not a logic defect)

## Symptom

`test/03_system/app/scv/feature/simple_distributed_textual_databases_spec.spl`
example "should prove that it hydrates raw bytes through a digest-verified
manifest" (REQ-030, line 1087) never finished in either sweep run (2026-12-13
full run, 2026-12-14 r2 probe). It is the "1 unfinished" of 152/156.

## Root cause (measured)

The example drives three full pure-Simple SHA-256 passes over 100 MiB
(`setup_item2_hydration_big`, `db_evidence_inspect_file`,
`db_evidence_hydrate_file`; all through `Sha256StreamV1.update` in
`src/lib/common/crypto/sha256.spl`) plus a 100 x 1 MiB read-back compare.
The spec has no `main`, so it runs on the interpreter
(`[engine-demotion] reason=jit-bail:no-main-fn`).

Scaled probe through the same setup/inspect/hydrate path, seed
`simple-local-20261205-lazyjit-beta.exe`, Windows host, one spec at a time:

| size | setup | inspect | hydrate | peak working set |
|------|-------|---------|---------|------------------|
| 1 MiB | ~259 s | ~258 s | ~282 s | 625 MB |
| 4 MiB | 1024 s | 1033 s | 1120 s | 625 MB |

Time is linear (~256-280 s per MiB per pass), memory is flat. No retention
leak. Projected 100 MiB: ~77,000 s for the three passes alone, against the
sweep's `--timeout 3600`. `SIMPLE_JIT_SPEC_ENTRY=1` gave the same rate at
1 MiB (808 s), so it does not help on this seed.

Earlier kills were by the host low-memory reaper, which other workers
caused. This example's own process stayed at 625 MB.

## Unblock condition

Pure-Simple SHA-256 throughput on the spec execution engine must reach about
the 3600 s budget, which needs about 100x the current ~4 KB/s. Two ways:
- run specs compiled (JIT/native), or
- give `Sha256StreamV1` an incremental native carrier. There is no
  incremental `rt_*` SHA-256 today, only the one-shot `rt_tls13_sha256`.

Do not shrink the 100 MiB oracle. The size is the requirement.

## Reproducer

Probe spec (untracked, kept outside the repo):
`C:/dev/keep/sweep-logs/goal-distdb/zz_probe_hydration_scale_spec.spl`
(`PROBE_MIB=1|4|16|100`), logs `probe1.log`, `probe4.log`,
`probe1_jit_diag.log` in the same directory.
