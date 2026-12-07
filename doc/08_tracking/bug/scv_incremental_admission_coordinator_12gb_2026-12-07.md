# SCV incremental admission: native-build coordinator reaches 12.5 GB (2026-12-07)

Status: FIXED by `93a9ba1ae45` ("perf(scv): select projected inventory rows in
linear work, not entries x prefixes"), landed while this was being measured.
A stage2 built from `66301b46394` (`883a5f5dfb3743cc`) peaks at 684 MiB in the
coordinator on the same row. Kept as the measurement record.

## Symptom

On release/1.0.0 `145b636bf83`, the full-CLI row
(`native-build --entry src/app/cli/_CliMain/main_and_help.spl`, row env of
`doc/08_tracking/bug/hir_mir_shard_retention_symbol_tables_2026-12-07.md`,
12 GB cgroup) never starts its first MIR shard child. The coordinator prints
`[scv] decode progress=50000/50704` and then grows to 12.5 GB of anonymous
memory (`RssAnon: 12553216 kB`), where it stalls at the cgroup limit.

The owner's rule is that the whole build fits in 6 GB. The coordinator alone
is at twice that before any frontend work starts.

## Measurement

Seed `c688899df5f4d1b1`, cwd a clean worktree at `145b636bf83`, cold caches.

| stage2 binary | built from | coordinator peak RSS |
|---|---|---|
| `98c8e97cf4578c3b` | `ef9d37bf43a` plus #15229 | 604 MiB (warm SCV state), 1146 MiB (cold init, binary `aad6f638c937af6e`) |
| `1bd109886580bcbf` | `145b636bf83` plus phase marks | 12.5 GB, three runs: cold init, warm decode, and after the older binary had completed an admission in the same worktree |
| `f5b20c451283ae73` | `145b636bf83` plus phase marks, with `7a80508a29c`, `d25c0f109cd` and `f8dfc0a9eef` reverted | 636 MiB |

So the growth comes with `7a80508a29c` ("feat(scv): BP-W1-SCV incremental
admission, projected decode, and handle reuse") and its two follow-ups. It
does not depend on prior SCV state in the worktree.

## Not established

- Which step holds the memory. The last line printed is the end of the
  inventory decode (50,704 entries). Candidates in the reverted change: the
  projected decode's per-row prefix match
  (`compile_source_inventory_decode_projected_v1`), and the admitted handle
  built after publication (`compile_source_inventory_admitted_handle_get_v1`).
- Whether smaller closures are affected. Only the full-CLI entry was run with
  the tip binary.

## Workaround used for measurement only

Parse-phase measurements in the bug record above were taken with binaries
built from a tree with the three commits reverted. Nothing is reverted in the
repository.
