# seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15 — seed `native-build --threads 2` of a 100-line fixture is OOM-killed at the 6 GB cap

**Severity:** P1 (owner rule 2026-12-07: > 6 GB build RSS is a bug; blocks the seed redeploy)
**Status:** open (not fixed in this lane)
**Found by:** site-J lane (`work/audit-followups-20261215`), 2026-12-15

## Binary

`~/.claude/handover/sub4-20261213/seed_efa9a1bacafe`, Rust seed built from
release/1.0.0 `efa9a1bacafe`, sha256 `fec6b1562a5c8773…`, aarch64.

## Command

cwd `/home/yoon/dev/simple-sub4-audit` (release/1.0.0 `efa9a1bacaf` + site-J lane), 15:48:04:

```
systemd-run --user --scope -q -p MemoryMax=6G nice -n 19 \
  env SIMPLE_BIN=<seed> <seed> test test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl
# the spec runs: env SIMPLE_BOOTSTRAP=1 <seed> native-build --source <dir> --entry <dir>/repro.spl \
#   --entry-closure --threads 2 -o <dir>/repro.bin
```

The fixture is the 70-line site-J probe (`/home/yoon/.claude/handover/sub4-20261213/sj_seed_findings/repro.spl`).

## Observed

The scope was OOM-killed at 15:50:44, ~2 min 40 s in (2 min 46 s CPU):
`run-r175a1bfe….scope: A process of this unit has been killed by the OOM killer`
(`/home/yoon/.claude/handover/sub4-20261213/sj_seed_findings/threads2_oom_journal.txt`). Peak RSS is the 6 GB cap (the scope also
holds the `test` harness process). Not recorded per process, because the kill
cut `/usr/bin/time` short.

For comparison, the same fixture on the same seed:
- `--threads 1` is refused up front (`per-file worker pool refused (hir_workers=1 mir_workers=0, need >= 2)`);
- no `--threads`: 324 s, 2,661,092 KiB max RSS (then fails at link, see
  `seed_efa9a1b_native_build_mcdc_probe_link_undefined_2026-12-15`);
- the same build log reports `hir-shard admission worker estimate=2097152 kB
  (coordinator peak 2687812 kB reserved for the coordinator only)`, so a
  2-worker pool plus the coordinator is budgeted at ~6.9 GB for a one-module
  entry.

## Next steps

Profile the 2-worker pool on a trivial entry. A 1-module fixture should not
size workers from the coordinator's compiler-closure estimate. Do not raise
the cap.
