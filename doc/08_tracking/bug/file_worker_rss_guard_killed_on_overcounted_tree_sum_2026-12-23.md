# native-build: RSS guard killed a file worker on an overcounted tree sum

Status: parts 1 and 2 fixed in source, not yet observed in a build (needs a
compiler rebuild). Part 3 (retry after a memory kill) is open.

## Incident (2026-12-23 20:40 KST, compiler source efde393263a)

`native-build` of `simple_test_runner`, file-worker pool, cgroup MemoryMax
26 GiB:

    [file-worker] owner=0/4@0 status=RSS-CAP exit=-2 subtree_rss_kib=16900753 tree_rss_kib=27765521 cap_kib=27262976 claimed=443 sealed=48 finished=false

- The scope's lifetime `memory.peak` was 25017232 KiB, below the cap and below
  the 27000832 KiB kill threshold. The guard's sum was above the cap itself.
- A 10 s RSS sampler shows owner 0 as worker 931052 (458 MiB) plus batch child
  1793839 (8199 MiB) seconds before the kill: 8.5 GiB, against the 16.1 GiB
  `subtree_rss_kib` the guard reported. It does not sample the `llc` children.
- Only 931052 was killed. 1793839 kept 8-9 GiB, compiled its 48 modules and
  was refused at publication, because the coordinator had sealed its rows CRASH
  ("MIR shard ledger refused a staged PASS in batch 1").
- Sealed rows are not retried, so the build could only fail at link.

## Cause of the overcount

Not a `VmRSS` sum: `shard_proc_subtree_rss_kib_v1` already reads `Pss`. The
walk reads one process after another, so it is not a snapshot. When a process
forks (every `llc` spawn) after its own `Pss` was read and before its child's
is, the parent is counted whole and the child's half is added again.

Measured with a C model of the walk over one 1500 MiB process that keeps
forking and exec'ing: 185 of 600 walks returned 1.5x the real size and about
as many returned 0.5x; fork to exec took 111-119 ms. Both batch children were
in codegen, which spawns `llc`, when the guard fired.

Not established: that this race produced exactly the 2026-12-23 number. One
fork explains 1.5x of the batch child; the rest was not decomposed.

## Fix

1. When the sum is over the threshold, `shard_cgroup_used_kib_v1` reads
   `memory.current - inactive_file` of this process's own cgroup, which counts
   each page once. The kill needs that figure over the same threshold too.
   Unreadable, cgroup v1, or a worker in another cgroup: the sum alone decides,
   as before. The cap and the threshold are unchanged. The pool monitor and the
   per-unit monitor both use it. Below the threshold nothing extra is read.
2. `shard_worker_kill_tree_v1` kills the worker and its descendants, matching
   each by start time, and answers true only once they are gone. Otherwise the
   rows are not sealed and the ledger is BLOCKED.

The batch child is meant to die with its worker already
(`native_build_child_bind_parent_v1`, parent-death SIGKILL). It did not here;
why was not established.

## Open: no retry after a confirmed memory kill

`hir_shard_recovery_release_memkill_v1` cannot simply be called here:

- it releases the rows of one exact owner. A file worker's rows belong to its
  round owners `<owner>+fork-m<round>`, which it does not enumerate;
- the killed unit also holds claims in the second (HIR) ledger under
  `<owner>~h<round>`; those need the same release or the retry cannot use them;
- the replacement worker runs beside the surviving ones, so the retry needs a
  bound on its memory (the fork path runs it alone).

## Also open

- The worker peak used to price pool admission comes from the same sum, so a
  fork race can record a peak that is too high and admit fewer workers.
- With `SIMPLE_PROCESS_TREE_RSS_CAP_KIB` in a cgroup shared with other
  processes, the cgroup figure includes them and confirms more readily.
- The fail-fast cancel in `run_ledger_shards` and the plain timeout in
  `shard_child_wait_bounded_v1` still kill only the direct child.
