# Stage 2 `test_runner_build`: E-TYPE-FLOAT-TEXT on `doc_generator` only in a file-worker unit

- **Date:** 2026-12-17
- **Status:** open (diagnostic fix landed on `work/stage2-compiler-tests-rows-20261217`; explicit `TestInfo` filter fix landed on `work/carbon-doc-generator-float-text-rel-20261217`, Stage 2 `test_runner_build` re-verification pending)
- **Run:** `boot-s6` stage2-compiler-tests, built from `c009fd00848`, Stage 2 sha256 `d562b7826cb3...`

## Evidence

`logs/test_runner_build.log`: exit 1 after 11873 s, max RSS 19.9 GB. There was no
signal and no RSS-guard kill. The unit worker `owner=0/2@0` failed about 97 s into
its run:

```
[typecheck] app.test_runner.nogc_sync_mut.doc_generator: E-TYPE-FLOAT-TEXT: 0:0:
  type mismatch: expected <enum@0x8ff125c0>, found <enum@0x8f5dda20>
[file-worker] owner=0/2@0 unit exit=1 hir_claimed=33 mir_claimed=0 orphan_picks=31
[file-worker] aggregate failure exit=1 failed_modules=33 ...; link blocked
```

`failed_modules=33` is that one error plus 32 unit-mates reported `BLOCKED`. The
other worker kept running for about 3 h before the aggregate failure.

## Narrowing

- The same binary native-builds a 3-line importer of `doc_generator` cleanly:
  159 modules, 3.09 GB, 421 s. It is also clean with the row's flags and env.
  Neither build took the file-worker unit route.
- So the trigger is unit mode: imports are interface-only HIR
  (`unit-tldr import interface-hir`), and the project-type method table is built
  from the unit's modules. `doc_generator`'s float sites are
  `"{t.mean_duration.value}"` and `_.p50_duration.value > 1000.0`, where
  `TestDurationMs.value: f64`. These are the first places to check once the note
  names the function.

## Fix in this lane (diagnostic only)

`HmInferContext.error_fn_names` records `current_fn_name` for each error. The
gate appends `|||NOTE:in fn <name>: resolved expected=<..> found=<..>`, built by
`match`, because Stage 2 native renders enum interpolation as `<enum@addr>`.
Spec: `test/01_unit/compiler/driver/typecheck_float_text_default_compile_gate_spec.spl`,
which went red to green.

## Fix in `doc_generator` (2026-12-17)

Replaced the untyped placeholder lambda `all_tests.filter(_.p50_duration.value > 1000.0)`
in both `src/app/test_runner/nogc_sync_mut/doc_generator.spl` and
`src/app/test_runner_new/doc_generator.spl` with an explicit typed helper predicate
`_is_slow_test(t: TestInfo) -> bool` (importing `TestInfo` from
`std.database.test_extended`) and an explicit `[TestInfo]` loop, eliminating
untyped receiver `.value` ambiguity in unit-mode typechecking.
Added regression spec `test/01_unit/app/test_runner/doc_generator_float_text_typecheck_spec.spl`.


## Verification Sweep (`carb2-L1`, 2026-12-18)
- **Status:** `verification_pending` (moved from `open`; base `03f158655a4`, PR `#18170` `9b17b48d150`)
- `test/01_unit/compiler/driver/typecheck_float_text_default_compile_gate_spec.spl` (SEED): **4/4 PASS** (`rcpt_carb2_l1_dg_gate`)
- `test/01_unit/app/test_runner/doc_generator_float_text_typecheck_spec.spl`: timed out at 180s (`exit 124`) on SEED and `STAGE2 run`
- `STAGE2 native-build` (`519d0a7279b1594d9d414a51528d97c924e265640529cd81d64221b44690dea7`) 159-module `doc_generator` probe: HIR lowered cleanly and MIR `fork-m0` passed 19/19 before 180s timeout (`exit 124`)
- **Blocker (`blk_stage2_unit_worker_rerun`):** Full rebuilt Stage 2 `test_runner_build` file-worker unit rerun and `doc_generator_float_text_typecheck_spec.spl` (>180s on SEED/STAGE2) remain pending.
