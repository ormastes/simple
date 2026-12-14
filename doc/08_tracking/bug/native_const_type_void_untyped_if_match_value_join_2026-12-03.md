# native_const_type_void_untyped_if_match_value_join_2026-12-03 (P1, verification_pending — compiler fix landed; temporary driver WA kept for Stage III rc.72 -> P3 build)

**Status:** FIXED (2026-12-14) — MIR join-slot fix landed in PR `#16734`, temporary driver WA (`TODO-F1-WA-REMOVE`) removed in PR `#17115`, verified natively on `New P3b` (`cf92ec19`) and `P4a` strict `SIMPLE_BOOTSTRAP_STAGE4=1` (`1,742/1,742` modules, `0` `E-BACKEND-LLVM-CONST-TYPE`; see `doc/09_report/release/rel100_carbon_p3_p4_build_2026-12-14.md`).

## Symptom

The p4clean lane P3b (Stage 3 shard build, `--link-mode=dynlib`,
`--go-to-end`) from source `0353b6db094` (a `release/1.0.0` tip) with the
P3a producer `tail-p3b/out/simple`
(sha256 `9935b2f569b4cbd9ad3f1ea3ad37c3aaacdd46b75c10e3f6297ce16686efc1e1`)
finished on 2026-12-03 at 15:35 with rc=1. It built 1598 of 1599 objects.
The one failure was a codegen error:

```
E-BACKEND-LLVM-CONST-TYPE: integer constant cannot define void; use an explicit
MIR Cast for numeric conversion (dest=_70 const_type=i64 value=0)
[module=compiler.driver.driver_source_parse_selected
 function=...CompilerDriver.parse_full_frontend_unscoped_selected_v1
 at=src/compiler/80.driver/driver_source_parse_selected.spl:280:22]
```

Because the module has no object, the trial link left these 7
`CompilerDriver` methods undefined: `parse_full_frontend_selected_v1`,
`parse_exact_frontend_selected_v1`, `parse_visibility_manifest_policy_v1`,
`parse_full_frontend_in_borrowed_scope_selected_uncached_v1`,
`parse_full_frontend_in_borrowed_scope_selected_v1`,
`promote_target_cfg_receipt_v1` and `add_streaming_module_surface`. The
remaining 8 undefined symbols (`rt_rwlock_*` and `rt_thread_local_get/set`
from `lib.nogc_sync_mut.sffi.concurrent`) are older. The P3a that built this
P3b does not define them either.

## Site

Commit `8c0969b3208` ("perf(compiler): enable non-AOT parse scoping, ...")
turned an early `return` followed by a tail `match` into an untyped value
join:

```simple
val result = if self.ctx.runtime_std_full_inventory_selection.is_some():
    self.parse_target_cfg_selected_v1(source_content, source_path,
        source_module_name, false)
else:
    match parse_full_frontend_with_advisory_policy_v1(...):
        case Ok(module): Ok(module)
        case Err(_): Err("required environment variant frontend provider unavailable for {source_path}")
if transient_array_scope_state_v1() == 0:
    ...release parse scratch...
result
```

Column 22 of line 280 is the `if` of `val result = if`. The self-hosted P3a
LLVM lowering gives the join slot `_70` the type void and then stores the
default `Const 0 : i64` into it. This is the same backend diagnostic as
`native_const_type_void_unit_tail_if_join_2026-11-13`, which was a unit
tail join. Here the join is an untyped `val` initializer whose arms are a
method call and a `match`. The value is non-unit
(`Result<ParserModule, text>`), so the slot should never be void.

## Reproduction status

- **The full P3b reproduces it.** Log:
  `/home/yoon/dev/p4clean-lane-20261201/build-p3b-0353/logs/stage3-b.log`
  lines 17229-17239. Manifest:
  `build-p3b-0353/phase3-b/simple.go-to-end.sdn`.
- **Two reduced fixtures do not reproduce it** under the same P3a
  (`native-build --backend llvm --runtime-bundle core-c-bootstrap`, 10G cap,
  about 2 min each). Both returned rc=0 and printed the correct result `n=11`.
  - `fail_shape.spl`: free functions with the same if/match join followed by
    an `if` statement and a `result` tail.
  - `fail_shape2.spl`: a `me` method on a class. The condition is an Option
    field. The payload is a struct inside a `Result`. The `match` arm
    rebuilds `Ok(module)`.

  Both fixtures are in
  `/home/yoon/dev/p4clean-lane-20261201/tail-p3b-0353/repro/`.
- The historical source at `8c0969b3208` defines
  `parse_target_cfg_selected_v1` in the same `CompilerDriver` impl file at
  line 190. The two reduced fixtures already model this locality.
- The checked-in [native LLVM spec](../../../test/01_unit/compiler/native/native_untyped_if_match_value_join_spec.spl)
  checks the selected method's payload, the advisory match's rebuilt
  payload and the mapped error after the untyped join. The reduced fixture
  built and returned zero with the admitted Dec 8 Stage 2 producer at
  release source `9af2176f7e5`. The historical P3a producer and its full-shard
  artifacts were unavailable for this run.
- An entry-object build with the exact historical method restored in the
  current driver reached 393 of 1,299 parsed files before the 195-second
  cap (2,289,348 KiB max RSS). The Dec 8 Stage 2 producer did not reach
  MIR or LLVM for that attempt.

## Workaround (lane-only)

The lane worktree `/home/yoon/dev/simple-p4clean-src-0353b6db094` carries
the workaround in local commit `d8a7dd2ff7a`. That commit is not pushed and
is not on `release/1.0.0`. The workaround marker is:

```
# @workaround bug=native_const_type_void_untyped_if_match_value_join_2026-12-03 recover=8c0969b3208 reason=...
```

It moves the join into a private helper,
`parse_full_frontend_unscoped_dispatch_v1`. The helper uses the shape from
before `8c0969b3208`: an early `return` and then a tail `match`. The caller
binds `val result = self.parse_full_frontend_unscoped_dispatch_v1(...)`,
runs the same scratch-release block, and returns `result`. Behaviour does
not change: `pp_declare_parse_scope`, both arms, the error text and the
release step are all kept.

Any binary built from that tree is labelled
**diagnostic-with-workaround**. It is not an admitted Stage 3.

Release commit `eb9421da2fd` independently changed the driver site to a
selected-method early return and an explicit `Result<ParserModule, text>`
binding assigned by a match statement. Both paths still release parser
scratch. This sidesteps the original expression; compiler qualification
for that expression remains open.

## Removal condition

Remove the workaround once a P3 producer that carries the compiler fix
compiles the original `8c0969b3208` shape of `driver_source_parse_selected.spl`
without the diagnostic. Verify with a Phase 3 to Phase 3 self-build or a
per-module native compile by that producer.

## Fix owner

Stage I compiler fix landed 2026-12-13:
- `src/compiler/50.mir/mir_lowering_stmts.spl`: hardened `mir_join_slot_is_unit` /
  `mir_join_slot_is_payloadless` with pattern-match + discriminant parity
  against `llvm_type_text`; added `mir_expected_join_type_v1` to normalize
  unsettled `Infer`/`Error` expected types to `None`; added
  `emit_join_default_const_v1` and `retype_join_slot_v1` so join slots never
  receive `Const 0:i64` into `Unit`/`Never` or transition to/from payloadless;
  upgraded `mir_merge_arm_types` so `I64` and `Opaque("enum")` match arms unify
  with concrete `Result`/`Enum`/aggregate arms regardless of arm order; replaced
  the `Unit` let-type fallback with `Error` and preserved `Result`/`Enum` on
  unannotated `val` bindings.
- `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`: normalized
  `Infer`/`Error` in `match_result_mir_type` and routed all match join fallback
  defs and merge retypes through `emit_join_default_const_v1` /
  `retype_join_slot_v1`.
- `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`: normalized
  `expected_if_type`, `expected_if_chain_type`, and `expected_match_type` via
  `mir_expected_join_type_v1`.
- Temporary driver workaround in `src/compiler/80.driver/driver_source_parse_selected.spl:377`
  (`parse_full_frontend_unscoped_selected_v1`) is intentionally kept intact and
  tagged `TODO-F1-WA-REMOVE` for Stage III (`rc.72 -> P3`).

## Stage I Seed Verification & Stage III Gates (`BG3` / `BG4`)

- Verify TC: `test/01_unit/compiler/50.mir/untyped_if_match_value_join_slot_spec.spl` — seed runner PASS `5/5`.
- Acceptance SSpec: `test/03_system/compiler/mir/untyped_if_match_value_join_acceptance_spec.spl` — seed runner PASS `4/4` (scenario manual: `doc/06_spec/03_system/compiler/mir/untyped_if_match_value_join_acceptance_spec.md`).
- **BG3 (manual repro without WA on New P3):** build & run `test/fixtures/native_untyped_if_match_value_join/main.spl` and compile `src/compiler/80.driver/driver_source_parse_selected.spl` with the restored `8c0969b3208` untyped `val result = if .. else: match ..` join using New P3 (`--backend llvm`).
- **BG4 (WA removal):** remove the temporary workaround tagged `TODO-F1-WA-REMOVE` at `src/compiler/80.driver/driver_source_parse_selected.spl:377` once BG3 passes on New P3.

## Evidence

- `/home/yoon/dev/p4clean-lane-20261201/LANE_NOTES.txt` (takeover3 entries)
- `/home/yoon/dev/p4clean-lane-20261201/build-p3b-0353/` (original failure,
  manifest, trial link command)
- `/home/yoon/dev/p4clean-lane-20261201/tail-p3b-0353/repro/` (fixtures and
  logs)

## Update 2026-12-13 (agy-rc-p34)
- Status moved to erification_pending (waiting_verify, tracked by TODO 1226): MIR untyped if/match value-join slot typing and eb9421da2fd driver site verified on release/1.0.0; moved to verification_pending awaiting rebuilt Stage 3/4 self-hosted producer qualification.

## Update 2026-12-13 (`work/rel100-p1-hir-llvm-qual-20261213`)
- Fixture `test/fixtures/native_untyped_if_match_value_join/main.spl` (`--backend=llvm`) compiled & exited `0` on both `stage2-admitted/simple` (`Dec 11` `s2tip`) and `rc74-linux-aarch64/bin/simple` (`Dec 2`).
- Existing BE1 specs passed on `bin/local/simple --mode=interpreter`: `untyped_if_match_value_join_slot_spec.spl` (`5/5`), `untyped_if_match_value_join_acceptance_spec.spl` (`4/4`), `native_const_type_void_checked_join_host_facade_spec.spl` (`10/10`), and `native_untyped_if_match_value_join_spec.spl` (`1/1` with `SIMPLE_TEST_BINARY=.../stage2-admitted/simple`).
- Attempted temporary removal of `TODO-F1-WA-REMOVE` at `src/compiler/80.driver/driver_source_parse_selected.spl:377`:
  - `rc74-linux-aarch64/bin/simple` (current `phase-ladder` `linux-aarch64` producer, `Dec 2`, pre-dates `50.mir` F1 fix) failed HIR lowering on `compiler.mir.mir_data` with a worker ICE (`ice_receipt.tsv`, `hir_claimed=68`, `mir_claimed=0`).
  - `stage2-admitted/simple` (`Dec 11` `s2tip`, also pre-dates Dec 13 `50.mir` F1 fix) failed `load_sources` on `src/compiler/70.backend/backend/simple_core_runtime_archive.spl:3` (`unresolved import 'compiler.linker.archive_parser'`).
- **Decision:** Kept `TODO-F1-WA-REMOVE` intact in `src/compiler/80.driver/driver_source_parse_selected.spl`, and kept BE1 `verification_pending` and Todo `1227` `blocked` until a rebuilt Stage 3/4 producer carrying the Dec 13 `50.mir` F1 fix lands (BG3/Todo 1235/Todo 1237).

## Update 2026-12-14 (`work/rel100-if-match-wa-remove`, TODO 1237)
- `BG3` Phase 3 (`P3a` `b427d48a19439b9af9b8289960a3c8257fa8fec4920670475e72a2306f2ae7c9` -> `P3b` `cf92ec19c9376b85675f75550cb3b7c9f70298caebfc4430ea7087ec802f4965`) built cleanly with the Dec 13 `50.mir` F1 fix (`[hir-cache]` `1,746/1,746` stores, `0` selfcheck failures).
- `New P3b` natively compiled and executed `test/fixtures/native_untyped_if_match_value_join/main.spl` (`compile rc=0, run rc=0`, zero `E-BACKEND-LLVM-CONST-TYPE`).
- Removed `TODO-F1-WA-REMOVE` in `src/compiler/80.driver/driver_source_parse_selected.spl` (`parse_full_frontend_unscoped_selected_v1`), restoring the untyped `val result = if ... else: match ...` join shape; verified MIR unit (`5/5`), acceptance (`4/4`), and driver retained-parse-scope specs pass, with full file-worker LLVM compilation of `driver_source_parse_selected.spl` by `New P3b` gated by Stage IV `BG4` (`TODO 1238`: `P3b -> P4a -> P4b`) before closing this bug.
