# MIR shard worker sometimes crashes before it claims a module

Status: open, seen three times, not reproduced on demand.

A native build of `test/01_unit/os/kernel/fs/fat32_chain_walk_spec.spl` with
MC/DC on failed on 2026-12-22 (ARM64 Linux host, Stage 2 compiler, sha256
starting 77ef6fae, release at 54896ecd04e):

    [mir-shard] owner=0/1@0 status=CRASH exit=-139 claimed=0 sealed=0 finished=false signal=SIGSEGV(11)

The same spec built in an earlier batch, and built again (11 of 11 tests) the
same evening in another worktree. The machine was busy but had about 90 GB of
free memory. No core file was kept. If it happens again, keep the core file and
the build log.

Second sighting, same evening and host: `fat32_read_spec.spl` with the same
compiler, driver sources from 2d36489d549. The log shows the same line, and the
build stopped with "MIR shard pass recorded no module verdict". Building it
again with core dumps enabled succeeded (10 of 10 tests), so there is still no
core file. Both failing builds had been started in a batch right after another
build in the same worktree.

Third sighting, 2026-12-23, same host and compiler: `fat32_raw_lfn_validator_spec.spl`
at fa5d69ef7e8, the fifth build of a batch. The log line is the same, 72 seconds
after the start and with about 98 GB of free memory. The next build of it
succeeded (14 of 14 tests) with core dumps enabled, so there is no core file.
