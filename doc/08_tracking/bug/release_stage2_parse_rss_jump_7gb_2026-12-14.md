# Release Stage 2 jumps from 0.4 GB to 6.8 GB at the end of parse on a small spec

- **Severity:** P1 (owner rule 2026-12-07: a build or test RSS over 6 GB is a bug; this
  blocks every Stage 2 direct-spec gate, and xray is killed at 10 GB)
- **Found:** 2026-12-14, lane sub4-s2-me-topup (rebasing the me-receiver core)
- **Component:** Rust seed MIR lowering (`stored_array_copy.rs`), which emits the Stage 2 code;
  first seen in the Stage 2 frontend/driver parse phase (native code, not the
  backend interpreter)
- **Status:** open, reopened after Fable review (fix in progress on `work/sub4-parse-rss-20261214`)

## Evidence

The same spec (`test/01_unit/compiler/backend/interpreter_mut_param_copyout_direct_spec.spl`,
2 examples) and the same source tree (`work/sub4-s2-me-topup-20261213` @ `21961fd736f`) were
run alone, each under `systemd-run --user --scope -p MemoryMax=10G` with `/usr/bin/time %M`:

| Stage 2 | Built from | Peak RSS | Result |
|---|---|---|---|
| `stage2_9fc1eef` (sha256 `21842ff93135c90c`) | `9fc1eef0872` (release base `3987e0a59d4` + core) | 844,324 KiB | 2/2 |
| `stage2_21961fd` (sha256 `eea1c638c042a4a7`) | `21961fd736f` (release base `9f08ee197f5` + core) | 7,161,116 KiB | 2/2 |
| `stage2_1ae6978_ctl` (sha256 `0ed49048a8ded36d`) | `1ae69785490` (release only, no lane core) | 7,161,460 KiB | 2/2 |

With `SIMPLE_PHASE_RSS=1 SIMPLE_COMPILER_PHASE_PROFILE=1`, both new binaries show:

```
+4793ms phase2:parse:file:done  (last file)  rss_kib=403584
+11049ms phase2:parse:returned               rss_kib=6800256   (+6.2 GB in ~6.3 s)
```

The release-only control reproduces the jump exactly, so it comes from release, not
from the lane's backend-interpreter diff. In `stage_parse`
(`src/compiler/80.driver/driver_orchestration.spl:449`), between the last per-file
parse marker and `phase2:parse:returned`, `parse_all_committing_impl()` allocates
about 6.2 GB after the final file is parsed.

Other specs on `stage2_21961fd`: alias_direct 7.41 GB, me-receiver direct 7.37 GB,
alias 7.15 GB, item4 9.59 GB, and xray killed at the 10 GB cap (rc 143).

## Commit range

`3987e0a59d4..1ae69785490` (177 commits). It was not bisected. `fbab91d69c6`
(the TODO-F1-WA-REMOVE refactor of `driver_source_parse_selected.spl`) was checked:
it keeps the scratch release inline, so it is not an obvious culprit.

## Closing gate

The same spec on a release Stage 2 peaks below 1 GB again (as on `stage2_9fc1eef`),
and `macho_internal_linker_darwin_flags_xray_spec` passes under 6 GB.

## Root cause (2026-12-14, lane sub4-parse-rss)

The memory is not allocated by parse. After the last file, `parse_all_committing_impl`
seals the TLDR pack (`driver_ir_shm_coordinator_seal_tldr_pack_v1` ->
`tldr_pack_seal_v1` -> `tldr_pack_open_bytes_v1`,
`src/compiler/80.driver/cache/tldr_summary_v1.spl:829`). A gdb backtrace taken at
2.8 GB RSS stops in `rt_array_copy` called from `tldr_pack_open_bytes_v1`.
That function calls `_tldrp_slice_bytes(bytes, ..)` once per module and per
section, and the release Stage 2 copies the whole pack `bytes` before every
slice and never frees the copy. RSS grows at about 3.4 GB/s, which is memcpy
bandwidth. `tldr_pack_open_bytes_v1` has 8 `rt_array_copy` calls in
`stage2_1ae6978_ctl` and 1 in `stage2_a5806bd` / `stage2_9fc1eef`. Over the
whole binary there are 4459 copy sites against 4053.

Stage 2 code is emitted by the Rust seed (`SIMPLE_NATIVE_BUILD_RUST=1`), so the
culprit is a seed change. `a5806bd` (1 copy) contains every release candidate except
`a630863265e` and `3655970d9da` (seed stored-array copy planner). **`3655970d9da`**
("treat unresolvable method and imported callees as array writes") added
`foreign_callee`: an imported function now counts as a possible writer of its
array argument. In `tldr_pack_open_bytes_v1`, `bytes` is passed to the
imported `bytes_read_le_at` inside the loops, so the planner now sees `bytes` as
"written after". The planner already treated
`_tldrp_slice_bytes(bytes, ..)` as a STORE, because `callee_keeps_param` was
true for any in-module callee that does not write the parameter, even one that
only reads its elements. Store plus later write produced a copy per call
(`src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs:366`).

## Fix

`callee_keeps_param` now also requires that the callee can retain the
parameter. A body whose every mention of the parameter is a scalar element
read (`p[i]`) or `p.len()` / `p.is_empty()`, and that has no closure, cannot
keep the caller's buffer, so the argument is not a store
(`param_only_scalar_reads`). Callees that return or store the parameter still
copy. The `foreign_callee` soundness rule is unchanged.

Seed MIR pins (`mir/lower/tests/stored_array_copy_tests.rs`):
- `argument_to_scalar_reader_callee_keeps_no_copy` (red 1 -> green 0)
- `parameter_sliced_in_loop_beside_foreign_reader_keeps_no_copy` (the Stage 2
  shape, red 1 -> green 0)
- `argument_to_callee_reading_and_returning_param_still_copies` (guard, 1)

Results: `stored_array_copy` + `array_move` 78/78, `stored_array_values` 18/18.

## Close evidence

Stage 2 rebuilt from `15c43dd3c29` (release `281e263137c` + fix) with the
sanctioned `bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2
--defer-stage2-compiler-tests --jobs=1`. Result: `stage2_parserss`, sha256
`4bdd804a8870769e`. `tldr_pack_open_bytes_v1` is back to 1 copy, and the binary
has 4280 copy sites in total.

| Stage 2 | spec | Peak RSS | phase2:parse:returned | Result |
|---|---|---|---|---|
| `stage2_1ae6978_ctl` (before) | interpreter_mut_param_copyout_direct | 7,161,460 KiB | 6,800,256 KiB | 2/2 |
| `stage2_parserss` (fixed) | interpreter_mut_param_copyout_direct | 911,704 KiB | 551,008 KiB | 2/2 |
| `stage2_parserss` (fixed) | macho_internal_linker_darwin_flags_xray | 5,350,224 KiB | 944,752 KiB | 8/8 |

Each row ran alone under `systemd-run --user --scope -p MemoryMax=10G`.

Close-evidence specs pin the seed tests and the planner check:
- `test/01_unit/compiler/mir/seed_scalar_reader_arg_no_copy_spec.spl`
  (reproducer, 2/2)
- `test/01_unit/compiler/mir/seed_copy_planner_retention_prevention_spec.spl`
  (prevention, 2/2)

Both were run on `stage2_parserss`.

## Fable review follow-up (2026-12-14)

The first fix (`c4f48acbf39`) was NO-GO. The exemption let a read-only
parameter alias a buffer that another argument of the same call writes:
`addret(mut xs, ys)` called as `addret(b, b)` returned 303, where the interpreter
gives 302. The exemption now applies only when the call passes no other
non-scalar argument (`sole_buffer`). Generator, future, actor, yield and await
bodies count as retention, like closures. New MIR and JIT value tests cover
m1-m4, m9 and `val c = b; addret(c, b)`; they fail on the old rule (303 vs 302)
and pass now.

Re-verified on `stage2_parserss2` (`a22bf51d56f4c4c1`, built from `184cb44f8f6`):

| Check | Result |
|---|---|
| copy-out direct spec | 918,448 KiB, 2/2; `parse:returned` at 557,136 KiB |
| xray | 8/8 at 5,343,840 KiB |
| `tldr_pack_open_bytes_v1` | 1 copy |

After rebasing on release (PR #17197 does not touch `stored_array_copy.rs`),
these pass:
- `mir::lower::tests` 1011/1011
- `jit_replaced_array_holder` 17/17
- `stored_array_values` 20/20

The review probes m/ and k/ show no regression against base.

Status stays open until this lands.

## Measurement Update (2026-12-18 ARM64 Linux `carbon-p0p1-L1` @ `18c911600a2`)

- `sh scripts/check/check-stage2-parse-rss.shs --selftest`: **PASS** (`PASS Stage 2 parse RSS measurement controls`).
- `git diff --stat 0e0d70012002..HEAD -- src/compiler/10.frontend/ src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`: **17 files changed** (2139 insertions, 445 deletions) — 16 files under `src/compiler/10.frontend/` and `stored_array_copy.rs` (including `9f91e39d138`, `2f266dd5d76`, `06530f365f4`), so `$STAGE2` (`ae468adb008329f4bd9565dc688a898f47f1408dbe58122bb6ba6fd9c02a0282`, built from `0e0d70012002`) predates those changes.
- Measured on `$STAGE2` (`0e0d70012002`) against `18c911600a2` with `SIMPLE_PHASE_RSS=1 SIMPLE_COMPILER_PHASE_PROFILE=1` and kernel `wait4` `ru_maxrss` (`/usr/bin/time` absent on host):
  1. `test/01_unit/compiler/backend/interpreter_mut_param_copyout_direct_spec.spl`:
     - `phase2:parse:start`: `rss_kib=273912`, `peak_kib=408124`
     - `phase2:parse:returned` (`+13708ms`, `ok=true errors=0`): `rss_kib=506608`, `peak_kib=506608`, `swap_kib=0` (no 6.8 GB parse jump)
     - `phase3:hir` hotspot (`lib.nogc_sync_mut.io.process_ops`): `peak_kib=1055552`, `ru_maxrss=1055552 KiB` (wall `83.39s`; exceeds `< 1,000,000 KiB` budget)
     - Result: **FAIL** (`exit 1`, 0/2 executed) at `phase3:hir:typecheck_fn_value` with `[E-TYPE-BOOL-TEXT]` (`src/lib/nogc_sync_mut/io/process_ops.spl:3756:22`, `fn shell_lines`: `expected=text? found=bool`).
  2. `test/01_unit/compiler/backend/macho_internal_linker_darwin_flags_xray_spec.spl`:
     - `phase2:parse:start` (`+31098ms`): `rss_kib=370256`, `peak_kib=408180`
     - `phase2:parse:returned` (`+90134ms`, `ok=true errors=0`): `rss_kib=968892`, `peak_kib=1036360`, `swap_kib=0`
     - `phase3:hir:loop:done` (`+382020ms`, 303 modules): `rss_kib=2108568`, `peak_kib=2434588`, `ru_maxrss=2434588 KiB` (wall `437.50s`; well under `< 6,000,000 KiB` budget)
     - Result: **FAIL** (`exit 1`, 0/8 executed) at `phase3:hir:typecheck_fn_value` with 3 `[E-TYPE-BOOL-TEXT]` errors (`process_ops.spl:3756` + `compiler.backend.linker.mold`: `find_size_linker_path`, `link_with_runtime`).
- **Status:** remains `open` until a tip-matched Stage 2 binary clears `check-stage2-parse-rss.shs` with `2/2` (`< 1,000,000 KiB`) and `8/8` (`< 6,000,000 KiB`).


## 2026-12-30 Lane A2 Telemetry (`spark-f0ce`, `linux_aarch64`, Stage-2 `6092edd06d1c`)

- 2026-12-30 vp-a2 (linux_aarch64 spark-f0ce, Stage-2 source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97 sha256=d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81): HELD verification_pending. check-stage2-parse-rss.shs --selftest PASS. Direct run --mode=interpreter under MemoryMax=8G MemorySwapMax=0 with SIMPLE_PHASE_RSS=1 SIMPLE_COMPILER_PHASE_PROFILE=1: (1) interpreter_mut_param_copyout_direct_spec.spl 2/2 PASS (rc=0, 1:13.02, process_ops parse peak_kib=534396, phase2:parse:returned rss_kib=883116 peak_kib=883116 swap_kib=0), BUT MaxRSS=2594464 KiB (2.47 GiB > 1000000 KiB cap); (2) macho_internal_linker_darwin_flags_xray_spec.spl FAIL rc=1 (6:52.18, 0/8 executed, process_ops parse peak_kib=860888, phase2:parse:returned rss_kib=2184396 peak_kib=2184400 swap_kib=0), 2x [W-TYPE-ARRAY-ELEM] in compiler.backend.linker.elf.elf_boot_link:1157,1168 AND MaxRSS=6714200 KiB (6.40 GiB > 6000000 KiB cap). Historical receipts kept. Evidence: doc/08_tracking/bug/evidence/rel100_vp_a2_stage2_cli_rss_2026-12-30.md
