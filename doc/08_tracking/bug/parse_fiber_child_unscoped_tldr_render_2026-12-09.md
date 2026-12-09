# Parse-fibers child renders TLDR companions outside any scope: 9 GB per child (2026-12-09)

Status: FIXED on `work/parse-shard-child-rss-20261209` (not yet landed).
Owner rule: the whole build tree must fit in 6 GB.

## Route

Parse-shard children run only when the per-file pool is off
(`SIMPLE_FILE_WORKERS=0`, `SIMPLE_MIR_SHARDING=0` or `SIMPLE_PARSE_SHARDING=1`).
The default split is `--parse-fibers` (`_driver_run_parse_fibers`,
`driver_parse_shard_entry.spl`); `SIMPLE_FILE_FIBERS=0` gives `--parse-shard`.

- Sanctioned Stage 3 uses the per-file pool: `config/bootstrap.sdn`
  `stage3_file_workers: 1`; `build-phase3-phase4.shs` defaults
  `SIMPLE_P3_COMPILE_MODE=file`; compiler default
  `NATIVE_PER_FILE_PIPELINE_DEFAULT_V1="1"`.
- FW=0 is still a documented opt-out (`--compile-mode=shard`, the
  bootstrap-from-scratch "low-memory route" smoke), and the p3 helper scripts
  and `profile-cross-language-full-matrix` set `SIMPLE_FILE_FIBERS=0`.
- Doc drift: `.claude/rules/bootstrap.md` lines 437/682 call shard mode the
  default and line 678 says `stage3_file_workers: 0`; scripts and config say
  otherwise. Not changed here.

The route is optional, not legacy, so it was fixed rather than deleted.

## Measurement

Full CLI (`src/app/cli/_CliMain/main_and_help.spl`), aarch64, FW=0,
`SIMPLE_MIR_SHARDING=1 SIMPLE_MIR_SHARD_COUNT=8`, 16 GiB cgroup, same checkout
path, run order base1, fix1, fix2(trace), base2, fix3, fix4. Phase markers
added to the fiber loop report per-window heap deltas
(`phase2:parse-fibers:window ... heap_parse_kib heap_tldr_kib heap_skeleton_kib`).

| run | binary | result | max simultaneous VmRSS sum | per child max |
|---|---|---|---|---|
| base1 | A `cfc6cdf4398ace4f` | OOM at 16 GiB, ~960/1024 files | 16,261 MiB | 9,124 / 6,509 MiB |
| base2 | A | OOM at 16 GiB, 976/1040 files | 16,242 MiB | 9,084 / 6,835 MiB |
| fix1 | B `4640a62e9403ce81` | one child killed at 13.9 GB anon | 13,837 MiB | 11,022 / 3,463 MiB |
| fix2 (trace on) | B | 2100 + 2272 files, 0 errors | 6,274 MiB | 4,134 / 3,576 MiB |
| fix3 | B | 2116 + 2256 files, 0 errors | 6,207 MiB | 4,034 / 3,532 MiB |
| fix4 | C `644ae8764cf33848` | 2112 + 2260 files, 0 errors; children end at 1.40 / 1.42 GB | 5,340 MiB | 3,590 / 2,695 MiB |

Base owner breakdown at 976 files (child 1): parse 353 MB, TLDR view+render
**5.99 GB**, skeleton warm 322 MB. The TLDR view runs a second low-level parse
(summary projector) and renders, ~3.3-6.2 MB per file, all in the permanent
heap; the promoted ParserModule and skeleton add ~0.35 MB/file each.

## Fix

- `CompilerDriver.parse_tldr_companion_scoped_v1`: parse, TLDR view, render
  and companion publish in one per-file transient scope; only the TLDR or the
  error text is promoted.
- `warm_skeleton_frontend_cache_scoped_v1`: skeleton text and its parse in
  their own scope.
- Teardown promotes the same owner set as the native-build TLDR emit
  (`_module_artifacts_emit_impl_v1`): frontend registries, flat-pool capture
  registry and module-resolve memo. The first fix omitted the last two; that is
  the suspected cause of the fix1 spike (rows born in one file's scope
  outliving it). fix4 (C) did not reproduce the spike; per-file permanent heap fell to ~80 KB (parse 101 MB + skeleton 66 MB over 2112 files, TLDR 0.8 MB).

Spec: `test/01_unit/compiler/driver/parse_fiber_tldr_scope_spec.spl` (5
cases: same TLDR as the retained route, publish = returned text and nothing on
error, per-file independence, error path, skeleton verdict parity).

## Identity

TLDR companions: byte-identical across base1/fix2 (1995 shared files) and
fix1/fix2 (3602). `test_runner_new` FW=0 native-build (4 parse-fiber children each), binary A vs C, same cache path: `a.out`, 234 objects (content hash multiset), 1 SMF, 264 SMF parts and 264 TLDR companions all byte-identical.

## Gaps

- Release tip `55833c9e520` does not build stage2: `link.spl:368` calls
  `site.has_context_type`, removed when `UsageSite.context_type` became
  Optional (`3f9ca1544d8`). Build trees used a local-only workaround plus the
  open #15584 strict-int hunk; neither is on this branch.
- Remaining in-scope transient peak 2-3 GB on the largest files
  (`expr_dispatch.spl` 763 KB); remaining permanent growth ~0.6 MB/file
  (frontend cache entries, which are the product).
- The plain `--parse-shard` retained path still keeps `parsed_entry_modules`.
- `doc/08_tracking/bug/parse_phase_rss_growth_2026-12-07.md` (~line 867)
  attributes a full-CLI OOM after `interface_index:done` to the FW=0 coordinator;
  that signature is this parse-fiber child bug.
