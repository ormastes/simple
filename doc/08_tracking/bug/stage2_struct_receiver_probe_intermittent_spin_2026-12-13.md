# Stage 2 intermittently spins in the struct-receiver admission probe (MIR lowering)

- **Severity:** P1 (blocks every Stage 2 build when it hits)
- **Found:** 2026-12-13, lanes sub4 push / seedab / me-topup
- **Component:** Stage 2 compiler (compiled-in MIR lowering), bootstrap gate
  `scripts/check/check-bootstrap-stage2-struct-receiver.shs`
- **Status:** fixed (cause isolated 2026-12-14; fix `e3f0d9df087`; verification below)

## Symptom

The first `native-build` in the gate compiles
`src/compiler/bootstrap_admission/bootstrap_struct_receiver_guard.spl` with
`SIMPLE_BOOTSTRAP=1 SIMPLE_NO_STUB_FALLBACK=1`. It sat at 99.9% CPU, one thread,
flat RSS (22 MB or ~426 MB), for more than 2 h. The progress log stopped at
`current=mir_setup:struct_prescan`. Stage 2 binaries built from release
`2f2aeb4b1b9` (seedab lane, deployed seed), `9799e11c7ba6` (push lane) and
`3a326b0e74f` (me-topup, binary saved as
`~/.claude/handover/sub4-20261213/stage2_3a326b0_probehang`) all hit it.

## Reproduction (intermittent)

```sh
cd <release checkout>
SIMPLE_BOOTSTRAP=1 SIMPLE_NO_DEPRECATED_WARNINGS=1 SIMPLE_NO_STUB_FALLBACK=1 \
  timeout 90 <stage2> native-build --target aarch64-unknown-linux-gnu --backend llvm \
  --runtime-bundle core-c-bootstrap --source src/compiler --source src/app --source src/lib \
  --entry-closure --threads 1 --cache-dir <fresh> \
  --entry src/compiler/bootstrap_admission/bootstrap_struct_receiver_guard.spl \
  --runtime-path <stage2-runtime-authority> -o <out>
```

Harness: `~/.claude/handover/sub4-20261213/hang/probe.sh`; logs `hang/*.log`.

| Run (stage2_3a326b0_probehang) | Result |
|---|---|
| 23:09–23:20: 5 runs | 3 timed out (60–240 s); with `SIMPLE_COMPILER_PHASE_PROFILE=1`, `mir_setup:struct_prescan` took 22.7 s (one-module closure), then it spun in `lower_to_mir` of the guard module |
| 23:21 onward: 7 runs, including cold `build/scv`, `setarch -R`, and under gdb | all passed in 5–30 s |
| old `stage2_5fc6704` (base `9ea36e1a072`), same source, same env | passed (5 s) |

So the trigger is compiler-side (the old binary passes on the same source). It is
nondeterministic, and it is not explained by ASLR or by the cold scv cache. Under gdb
the run completed, so no backtrace was captured (`ptrace_scope=1` blocks attaching).
Candidate compiler range: `9ea36e1a072..2f2aeb4b1b9`. That covers MIR commits
65b03174aa0, 9857250a0b2, 6620ad6d2d4, 2f36688b423 (prescan now calls
`function_signature_ownership_proof(..., true)`), d54560a6e15, e8dd0e075ea and 707f93e4a02.

## Mitigation

The gate's first `native-build` is now bounded by
`STAGE2_RECEIVER_PROBE_TIMEOUT_SECONDS` (default 600), so a spin fails the gate
instead of holding the build for hours.

## Closing gate

The cause is identified with a backtrace or a deterministic reproducer, fixed, and the
probe passes 10/10 on a Stage 2 built from the fix.

## Concurrency experiment (2026-12-14)

The same harness was run 4 copies at a time from one source tree, `SIMPLE_BOOTSTRAP=1`,
each copy with its own `--cache-dir`. The normal run is 5–7 s.

| Round | Cache scope | Results |
|---|---|---|
| a (3 copies) | shared `default` | 7.5 s, 7.3 s, **120 s** |
| b | shared | 5.4 s, **SIGSEGV (rc 139) at `mir_setup:struct_prescan`**, 5.3 s, 5.2 s |
| shA, shB (warm) | shared | 8 of 8 ok in about 5 s |
| scB | distinct `SIMPLE_CACHE_SCOPE` per copy | **spin killed at 263 s**, 5.3 s, 5.3 s, **136 s** |

Inspected live, the spinning copy (scB1) showed:
- `wchan` 0, one thread, 105 non-voluntary context switches.
- No change in `rchar`/`wchar` over 5 s.
- No lock, cache or temp files open; only its stdout log.

It is a pure single-thread compute loop, not a lock, CAS or I/O wait. A per-copy cache
scope does not prevent it. A scv snapshot store populated by the old binary does not
trigger it (2 of 2 ok), and ASLR off does not prevent it.

A SIGSEGV in the same phase points to memory unsafety in the compiled Stage 2 MIR setup
or lowering. Garbage or cyclic data would explain both outcomes: a crash, or a walk that
never ends. Concurrency only raises the hit rate, through memory pressure or
page-content variance.

Next step: catch a spinning copy as a gdb child while 3 peers run, and sample `bt`.

## Root cause (2026-12-14)

A use-after-free of the custom-primitive registry `custom_primitive_names`
(`src/compiler/10.frontend/core/types.spl:781`). Two commits combine:

1. **Latent defect, since `53afb8c62cb` (2026-10-16).** `type_pools_promote_hir_owners`
   (`types.spl:1917` before the fix) promoted each registry through a one-element
   array literal: `_type_pool_promote_root_text([custom_primitive_names])`, then
   `rt_array_free(root)`. This is correct only while the literal aliases the registry.
2. **Trigger, seed commit `36070c45cdf` (#16705, 2026-12-13 17:26).**
   `snapshot_stored_array` (line numbers as of that commit: `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs:201`,
   called from `lowering_expr_collection.rs:454`) makes the seed emit `rt_array_copy` for
   every array-typed place stored in an array literal. The seed compiles Stage 2, so in
   Stage 2 the literal now holds a copy. The copy is promoted and the real registry stays
   stamped with the parser's transient scope.

`driver_end_transient_parse_scope` (`src/compiler/80.driver/driver_source_parse_support.spl:431`)
then frees the registry, and the module global keeps the dead handle. The next reader is
`custom_primitive_find` (`types.spl:951`), reached from
`mir_method_receiver_is_handle_word_v1` (`src/compiler/50.mir/_MirLowering/module_lowering.spl:168`)
in `prescan_one_function_v1`. Its loop `while i < custom_primitive_names.len()` reads the
length from whatever now occupies the freed header. Inferred from the backtraces (every
sample sits in the heap registry check under `rt_array_get`): each read fails that check
and yields nil, so the loop only ends when `i` reaches that value.

This explains every observed outcome. The `len` values were read in gdb; the outcome
assigned to each is inferred, not timed per value:

| Freed slot now holds | `len` read | Outcome |
|---|---|---|
| nothing new (frontend cache warm, few allocations) | the old length | pass in 5 s |
| a small heap object or zeros | small or 0 | pass |
| an array buffer of tagged pointers | 412,152,657 | "slow": about 120 s |
| text bytes (paths, sha256 hex from cache manifests) | about 7e18 | spins forever |

The hit rate follows allocation volume after the free, which is why a cold cache scope
and concurrent copies raise it and ASLR does not matter. `stage2_5fc6704` never hung
because its seed predates `36070c45cdf`.

## Evidence

Harness and logs: `~/.claude/handover/sub4-20261213/hang/rootcause/`. All runs are
`stage2_3a326b0_probehang` launched as a gdb child, 4 at a time, a fresh
`SIMPLE_CACHE_SCOPE` per copy, SIGINT after 20–40 s.

- 73 of 96 runs spun. Every backtrace is the same (`spin_bt_r_0_1.log`, `spin_bt_r_1_1.log`):
  `rt_array_get` ← `custom_primitive_is_name` ← `mir_method_receiver_is_handle_word_v1`
  ← `MirLowering.prescan_one_function_v1` ← `prescan_module_functions_v1`
  ← `prescan_module_struct_names` ← `CompilerDriver.lower_to_mir_with_target_context`.
- At the stop, the handle in `custom_primitive_names` points at memory that is not an
  array header: `0x1898f311 0x1898f351 …` (`spin1.txt`), or ASCII such as
  `src/app/llm_caret/claude_full/br` (`spin_ascii_header_*.log`).
- At entry to `prescan_module_struct_names` the old binary's handle is a registered live
  array (`len 0, cap 16`) in 3 of 3 runs. The new binary's handle address holds a
  different object each run (an unrelated 12-element array, a non-array object, zeros)
  and was unregistered in 1 of 3 (`prescan_entry_{old,new}_*.log`).
- Disassembly of `type_pools_promote_hir_owners`: the old binary calls
  `rt_array_new, rt_array_push_i64_raw, rt_transient_heap_promote, rt_array_free` per
  registry; the new one calls `rt_array_copy` first.
- No segfault was captured in these 96 runs. The earlier rc 139 fits the same stale
  handle (a reused slot that passes the header check and yields a non-text element), but
  that path has no backtrace.

## Fix

`e3f0d9df087` (already on `release/1.0.0`, found independently by another session on the
same binary; tracking row `stage2_prescan_hang_array_literal_promote_root_copy_2026-12-13`)
passes the registry handle itself to `rt_transient_heap_promote`, with no literal, in
`types.spl`, `_Ast/decl_nodes.spl`, `_ParserDecls/enum_module_body.spl` and
`_ParserDecls/extend_decls.spl`. None of the hanging binaries contain it.
`c1f908a9197` also replaced the seed's unconditional snapshot with write-analysed copies.
The remaining literal-wrapped promote sites (`provider_metadata.spl:278`,
`switch_operators_calls.spl:187`, `ast_coverage_inventory.spl:68`) wrap Dict or text
values, which the snapshot never copied. Root lists built with `.push(<array place>)` were
audited (Fable review, 2026-12-14): the only variable root list is built with the extern
`rt_array_push` (`transient_owner_sffi.spl:93`), which the seed snapshot never wrapped, so no
further carrier exists and no follow-up bug is needed. `stage2_seedab_A` shows the same
`rt_array_copy` in `type_pools_promote_hir_owners`.

Regression test: `STAGE2_RECEIVER_STRESS_COPIES=4 sh
scripts/check/check-bootstrap-stage2-struct-receiver.shs <stage2> <runtime> <target> <backend>`
runs receiver-only probes 4 at a time for 3 rounds, each in a fresh cache scope and bounded
by `STAGE2_RECEIVER_STRESS_TIMEOUT_SECONDS`. The unit-level check is
`test/01_unit/compiler/frontend/flat_type_pool_scope_owner_spec.spl` (3 of 3 pass at this
head).

## Verification (2026-12-14)

Same host, same source tree, aarch64 `--backend llvm`, a fresh `SIMPLE_CACHE_SCOPE` per
probe. "Before" is `stage2_3a326b0_probehang`. "After" is the Stage 2 the push lane built
from `d37a01a4f79` (release `d7a99164f86` plus that lane's commits), whose source contains
`e3f0d9df087` and `c1f908a9197`; saved as `stage2_d37a01a_fixed`.

| Check | Before | After |
|---|---|---|
| Stress mode, 4 at a time | **FAIL, 9 of 12** timed out (60 s) | PASS, 20 of 20 in 33 s |
| Same harness under gdb, 4 at a time | 73 of 96 spun | 12 of 12 ok |
| 10 serial probes | not run | 10 of 10 in 55 s |
| Registry handle at `prescan_module_struct_names` entry | reused slot, 3 of 3 | live registered array (`len 0, cap 16`), 3 of 3 |
| `type_pools_promote_hir_owners` calls `rt_array_copy` | yes | no |
| Gate inside the Stage 2 build | timed out | PASS |

Limits of this evidence:

- Both fixes are in the "after" binary, so the runs do not separate `e3f0d9df087` from
  `c1f908a9197`. `e3f0d9df087` removes the literal at this site; whether the seed change
  alone would have been enough was not tested.
- With a warm cache scope the pre-fix binary passes the stress (12 of 12). The per-copy
  fresh scopes are what make the stress mode a regression test.
- A Stage 2 build from this branch's own head (`cbf3beacac1`, base `d7a99164f86`) did not
  complete: the seed timed out twice at 300 s on
  `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`
  (`~/.claude/handover/sub4-20261213/s2build_prescan_012413.log`). The likely reason, not
  confirmed: that base lacks the
  stored-array planner bound `9778a302b70` (#16926), which `d37a01a4f79` and the current
  release tip have. It is unrelated to this bug; rebase onto the release tip before
  building from this branch.

Unit-level red/green: `test/01_unit/compiler/frontend/type_pool_promote_by_handle_contract_spec.spl`
pins the carrier form in `type_pools_promote_hir_owners`. It fails (0 of 1) against
`types.spl` from `e3f0d9df087~1` and passes (1 of 1) at this head.
