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

### Repeat runs on the release tip (2026-12-09, after review)

Rebased onto `5a1e614eeae`. Fix D `6cfc3036171ac3c2` (this branch) and base E
`710be14ea14378b1` (tip), same local build patches (see Gaps), same 16 GiB
cgroup and checkout, run order d1, e1, d2, e2, d3. Cold = fresh cache dir and
cache scope; d3 reuses d2's. Wall time is to the `[parse-shard] 2/2` marker
(E: to the cgroup kill).

| run | cache | tree RSS peak | per-child max (sum) | wall | `[parse-fibers]` per child: hits / misses / skeletons / skel. failures |
|---|---|---|---|---|---|
| d1 | cold | 5,195 MiB | 3,590 + 2,833 (6,423) MiB | 677 s | 0/4289/2044/0, 0/4117/1973/0 |
| e1 | cold | 16,273 MiB, killed at 16 GiB | 9,300 + 6,667 MiB | 334 s | none (killed) |
| d2 | cold | 5,024 MiB | 3,590 + 2,732 (6,322) MiB | 674 s | 0/4410/2101/0, 0/3996/1916/0 |
| e2 | cold | 16,192 MiB, killed at 16 GiB | 9,201 + 6,645 MiB | 324 s | none (killed) |
| d3 | warm (d2) | 3,987 MiB | 2,372 + 2,001 (4,373) MiB | 428 s | 3717/259/1907/0, 4372/58/2110/0 |

No fix1-style spike in d1-d3 (two cold, one warm) or fix4. The spike is still
unexplained; it may have been B-specific or a rare event these runs did not
hit. Permanent heap per file stays ~80 KB (parse ~101 MB + skeleton ~66 MB
over ~2100 files; TLDR < 1 MB).

**The 6 GB margin is thin.** The simultaneous tree peak is 5.0-5.2 GB, but the
per-child maxima alone sum to 6.3-6.4 GB on cold runs (fix4: 6,285 MiB; fix3
peaked at 6,207 MiB), so two children peaking together would cross 6 GB. The
remaining owners are the 2-3 GB in-scope transients of the largest files.

`test_runner_new` FW=0, E vs D, unique cache scopes, HIR pool admitted
(`LD`/`LLVM_CONFIG` removed from the env; with them the pool is refused):

- `[parse-fibers]` totals equal: files 264, hits 0, misses 491, skeletons 227,
  skeleton failures 0.
- Coordinator `[frontend-cache] hits=210 misses=54 parses=85` on both, so the
  skeleton warm is consumed the same way. HIR is lowered in-process (the HIR
  shard pool is warm-up only; `[hir-shard] done ... claimed=0
  skeleton_parses=0` on both).
- Wall: E 1305 s, D 1303 s (earlier pair: 1270 / 1251 s).
- Bytes: `a.out`, 234 objects, 264 SMF parts, 264 TLDR companions identical.
  The one SMF differs only in trailer bytes 6/7, the known
  `smf_trailer_platform_arch_nondeterministic_2026-12-09.md`.

## Fix

- `CompilerDriver.parse_tldr_companion_scoped_v1`: parse, TLDR view, render
  and companion publish in one per-file transient scope; only the TLDR or the
  error text is promoted.
- `warm_skeleton_frontend_cache_scoped_v1`: skeleton text and its parse in
  their own scope.
- Teardown promotes the same owner set as the native-build TLDR emit
  (`_module_artifacts_emit_impl_v1`): frontend registries, flat-pool capture
  registry and module-resolve memo. The first fix (binary B) omitted the last
  two.
- **The fix1 spike is unexplained.** Omitting those two owners does not
  separate B from base: the capture registry is written by the first parse on
  every frontend cache miss (`frontend.spl:209`), and the base route
  `parse_exact_frontend_selected_v1` never promoted it either; the resolve
  memo's only use in `module_artifacts_v1.spl` (~line 379) is outside the TLDR
  view. B spiked once in three runs (fix1) and ran clean twice; see the
  repeat runs below for the final binary.

Spec: `test/01_unit/compiler/driver/parse_fiber_tldr_scope_spec.spl` (5
cases: same TLDR as the retained route, publish = returned text and nothing on
error, per-file independence, error path, skeleton verdict parity).

## Identity

TLDR companions: byte-identical across base1/fix2 (1995 shared files) and
fix1/fix2 (3602). `test_runner_new` FW=0 native-build (4 parse-fiber children each), binary A vs C, same cache path: `a.out`, 234 objects (content hash multiset), 1 SMF, 264 SMF parts and 264 TLDR companions all byte-identical.

## Gaps

- Stage2 does not build at release tip `5a1e614eeae` either (the earlier
  `link.spl` break was fixed by #15655): `driver_compiler_type.spl:86` fails
  SPL-PAT-001 (`Some(_)` on an `i64`; open #15584 fixes it), and
  `_MirLowering/returned_struct_free_v1.spl:545` reads `SymbolId.name`, which
  does not exist (`194839ddd57`). Both measurement binaries (fix and base) were
  built with the #15584 hunk plus a local drop of that one `Var` arm; neither
  patch is on this branch.
- Remaining in-scope transient peak 2-3 GB on the largest files
  (`expr_dispatch.spl` 763 KB); remaining permanent growth ~0.6 MB/file
  (frontend cache entries, which are the product).
- The plain `--parse-shard` retained path still keeps `parsed_entry_modules`.
- `doc/08_tracking/bug/parse_phase_rss_growth_2026-12-07.md` (~line 867)
  attributes a full-CLI OOM after `interface_index:done` to the FW=0 coordinator;
  that signature is this parse-fiber child bug.
