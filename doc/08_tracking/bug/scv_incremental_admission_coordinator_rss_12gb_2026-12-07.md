# native-build coordinator exceeds 12 GB after SCV decode (2026-12-07)

Status: FIXED by PR #15258 (`93a9ba1ae45` "perf(scv): select projected
inventory rows in linear work, not entries x prefixes", `e497fbc2430`; both
on release/1.0.0). Found while measuring the HIR slope
(`hir_mir_shard_retention_symbol_tables_2026-12-07.md`, "HIR loop scratch");
the measurements there were taken with the suspect change reversed.

## Symptom

`compiler_cli_build` row env, entry `src/app/test_runner_new/main.spl`,
`SIMPLE_MIR_SHARDING=1 SIMPLE_MIR_SHARD_COUNT=8`, 12 GB cgroup,
`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=12000000`.

A stage2 built from release `145b636bf83` prints the `[scv] decode
progress=.../50642` lines (or `cold-init scan` / `cold-apply done` on a fresh
tree), then grows about 100 MiB per second in the coordinator process and is
terminated at the 12 GB tree budget (`rc=143`). It never prints
`build-session: id=1`. No MIR shard child is spawned, so no phase of the build
can be measured.

| stage2 | source tree | coordinator RSS at `build-session` |
|---|---|---|
| `87fab4fdeef7cf62` | release `145b636bf83` | never reached; 12.5 GB at 160 s |
| `13c253c1ff2917c4` (another lane's build) | release `145b636bf83` | never reached; 12.4 GB at 180 s |
| `a818fdce54b2e630` | `145b636bf83` with PR #15228 reversed | 350 MiB |
| `98c8e97cf4578c3b` | release `ef9d37bf43a` plus the #15229 change (before #15228) | 350 MiB |

Both a warm snapshot tree (`[scv] decode`) and a fresh one (`[scv] cold-init`)
show it, so it is not a first-run cost.

## Suspect

PR #15228 (`ade5016cc0d`, "bp-w1-scv"): reversing exactly that merge
(`git diff ade5016cc0d^1 ade5016cc0d | git apply -R`) restores the 350 MiB
coordinator. The other PRs between `ef9d37bf43a` and `145b636bf83` were not
reversed one by one.

Lead, not established: `compiler_source_authority_inventory_rows_v1(root,
authority, false)` now takes the projected read
(`compile_source_inventory_read_admitted_projected_v1` with one prefix per
manifest row) outside any transient scope, over a 50,642-entry inventory.

## Reproduce

Any stage2 built from `145b636bf83`, row env above, 12 GB cgroup:
`native-build --entry src/app/test_runner_new/main.spl --backend=llvm
--low-memory --mode dynload --entry-closure --threads 2`. Sample the
coordinator RSS once a second; it passes 8 GB within two minutes.

## Second sighting and fix confirmation (parse-phase lane)

Same defect, found independently on the full-CLI entry
(`src/app/cli/_CliMain/main_and_help.spl`) in a clean worktree at
`145b636bf83`. The suspect is the same change: PR #15228 is the three commits
`7a80508a29c`, `d25c0f109cd` and `f8dfc0a9eef`.

| stage2 | source tree | coordinator peak RSS |
|---|---|---|
| `1bd109886580bcbf` | `145b636bf83` plus phase marks | 12.5 GB (`RssAnon: 12553216 kB`), three runs: cold init, warm decode, and after an older binary had completed an admission in the same worktree |
| `f5b20c451283ae73` | `145b636bf83` plus phase marks, the three commits reverted | 636 MiB |
| `883a5f5dfb3743cc` | `66301b46394` (contains #15258) plus the parse fix | 684 MiB (host was swapping during this run; the coordinator still spawned its shard child, which the broken binaries never did) |

So the fix holds on the full-CLI row as well.
