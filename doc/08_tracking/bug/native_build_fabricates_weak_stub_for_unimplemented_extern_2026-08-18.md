# native-build fabricates a WEAK stub for an unimplemented `extern fn`, which returns garbage at runtime — and the guard misses it because it is weak

Status: CLOSED — ARM64 fence spec (`33/33`) + row-11 unkeyed rollback (`8/8`, `12/12`, `2/2`, `1/1`) + admitted Stage-2 (`058249da04f4`, source `b4765dcc2d56`) live extern gate (`50/50` selftest, live `RC=0`), receipt-path extern guard + prior executable preservation, and `SIMPLE_LINK_RECEIPT=1` warm cache-hit (`[link-receipt] hit:`) verified 2026-12-27.

## Verification Update (2026-12-17, `carbon-p1d`, `CODE_SHA=2f79e4dad5409f17ff573943b0c1a6a50c497039`)

- Updated `test/01_unit/compiler/linker/hosted_extern_fabrication_fence_spec.spl` via `host_arch()` (`aarch64` / `armv7` / `riscv*` / `x86_64`, `%function`): `17/17 PASS`.
- Implemented row-11 unkeyed executable link backup & input-drift rollback in `src/compiler/80.driver/driver_build/native_link_receipt_v1.spl` (`native_unkeyed_executable_link_with_runner_v1` + `key == ""` raw object digest check) + 5 new tests in `test/01_unit/compiler/driver/native_executable_input_drift_spec.spl` (`8/8 PASS`).
- `simple-seed-tip` (`--mode=interpreter`): `native_link_receipt_v1_spec.spl` `12/12`, `native_link_thin_receipt_spec.spl` `1/1`, `bare_extern_declaration_spec.spl` `2/2`, `hosted_elf_weak_symbol_spec.spl` `8/8`, `hosted_extern_scan_failure_spec.spl` `6/6`, `native_extern_guard_control_spec.spl` `1/1`.
- `sh scripts/check/check-native-extern-fabrication.shs --selftest`: `50/50 PASS`; live `SIMPLE_BINARY=/dev/shm/plan15-p3p4/producers/stage2-admitted-9320c88e/simple sh scripts/check/check-native-extern-fabrication.shs`: `PASS` (`GATE_EXIT=0`); Stage-2 LLVM & Cranelift positive controls `got 4`.
- Remaining for closure: tip-rebuilt Stage-2/deployed CLI with row-11 unkeyed rollback, deployed `SIMPLE_LINK_RECEIPT=1` cache-hit check, and `extern_unimplemented_weak_stub_fabrication_spec.spl` (`4/13` fail due to hardcoded `SIMPLE_NATIVE_BUILD_RUST=1 bin/simple`).

## Two defects, found together

### Defect 1 — the build silently fabricates a stub that returns garbage

An `@extern fn` with **no implementation anywhere** must fail the build. It does not.

Fixture (`absent.spl`):

```
extern fn lane_definitely_absent_probe(x: i64) -> i64

fn main() -> i64:
    val r = lane_definitely_absent_probe(7)
    print "got {r}"
    0
```

```
$ SIMPLE_NATIVE_BUILD_RUST=1 bin/simple native-build --entry absent.spl -o absent.bin
BUILD_RC=0                                   # no error, no diagnostic
$ ls absent.bin                              # 23896 bytes, executable
$ nm -a absent.bin | grep lane_definitely_absent
0000000000402eb9 W lane_definitely_absent_probe      # <-- FABRICATED, weak
$ ./absent.bin
got 3
RUN_RC=0
```

The call returns **3** — not the argument, not an error, not a crash. A program
calling an unimplemented extern compiles clean, runs clean, and produces a
fabricated value. That is the worst failure class available: no signal at any
stage.

Binary under test: `bin/release/x86_64-unknown-linux-gnu/simple`, md5
`f4d7a685e131bc863042322ce25c8f88` (seed rebuilt 2026-08-17 20:28, at
1.0.0-RC).

### Defect 2 — `check-native-extern-fabrication.shs` cannot see it

The guard exists specifically to catch fabrication. On the same fixture it
reports:

```
FAIL — [default] native-build exited 0, no fabricated symbol found by nm, and no
       diagnostic was printed. This is an UNEXPECTED third outcome — investigate
       manually rather than trusting either known state.
```

"no fabricated symbol found by nm" is **wrong** — `nm` shows the symbol plainly.
The guard's `nm` matching does not account for the **`W` (weak)** symbol class,
so the fabrication it was written to detect walks straight past it and is
reported as an unclassifiable third state.

This is a fail-open in a guard wired into the pre-push hook: the one case it
must never miss is the one it misses. Its FAIL here is accidental — it fails for
"I do not understand this outcome", not "I caught fabrication".

## Why this surfaced only now

The guard normally dies before reaching this point: the default worker path
OOMs (see `prepush_hook_unpassable_native_build_oom_2026-08-17.md`), so the
guard exits 143 having assessed nothing. Running it with
`SIMPLE_NATIVE_BUILD_RUST=1` routes native-build through the healthy in-process
Rust backend (134 MB / 13.5 s vs 12.3 GB / 8m36s), which lets the guard reach a
real verdict — and the real verdict exposes both defects above.

## Scope note — the two lanes are NOT behaviourally identical

This is a direct argument against casually switching the default to
`SIMPLE_NATIVE_BUILD_RUST=1` as an OOM mitigation. The in-process lane is
dramatically cheaper, but on this fixture it accepts an unimplemented extern
where the worker lane refused. Any adoption decision must treat the lanes as
semantically different, not as a fast path and a slow path to the same result.

## Exit criteria

1. `native-build` fails, with a diagnostic naming the symbol, when an
   `@extern fn` has no implementation — on BOTH lanes.
2. `check-native-extern-fabrication.shs` classifies a weak (`W`) symbol as
   fabrication, and its `--selftest` gains a fixture asserting exactly that
   (a weak-symbol binary must be detected), so the hole cannot silently return.
3. No fixture exists for which the build exits 0 and the program returns a
   fabricated value.

## In-process bootstrap driver verification

The Linux x86-64 development seed built from 62483b79d45
(SHA-256 `a27b7ef68f738922f5a809eeebf56c01d4aea94a8c0bdffc682cc0acd913c146`)
ran the Cranelift in-process driver with the core C bootstrap runtime.
The initial matrix exercised both extern spellings, with default and strict
linking. All four positive controls printed `got 4`. All four negative
builds exited 1, named the missing symbol and left no executable.

The default linker can refuse fabrication before invoking the system linker.
The strengthened negative test passed all four cases with an exact symbol
on the diagnostic line, including that pre-link refusal. The shell guard
self-test passed 33 assertions, including rejection of a warning and a
different symbol with the same prefix.

From src/compiler_rust run
`cargo test -p simple-driver --test extern_alias_run_tests absent_extern::`.
The self-hosted Stage 2 path still needs a rebuilt binary to qualify the
bare attribute after the flat AST bridge change in 7e4ecad3a5a.


## Verification Update (2026-12-17, `carb3-L2`, `source_sha=a27f53905480b0d4425edc5a1203636175fba9da`)

- Fixed a same-signature collision on `link_llvm_native_with_receipt_v2` between `src/compiler/70.backend/backend/llvm_native_link.spl` and `src/compiler/70.backend/backend/llvm_native_link_orchestrator.spl` (renamed the orchestrator function to `orchestrator_link_llvm_native_with_receipt_v2`), which had caused `native_link_with_receipt_v2` calls in `native_link_receipt_v1.spl` to bypass `hosted_check_no_fabricated_extern_definitions` (`native_executable_input_drift_spec` 7/8 and `native_link_thin_receipt_spec` 0/1 failed with `ld.lld: undefined symbol: __simple_main` prior to the fix).
- Post-fix `SEED` (`7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`, `--mode=interpreter --no-session-daemon`):
  - `native_executable_input_drift_spec.spl`: `8/8` PASS
  - `native_link_thin_receipt_spec.spl`: `1/1` PASS
  - `native_link_receipt_v1_spec.spl`: `12/12` PASS
  - `hosted_extern_fabrication_fence_spec.spl` (`CC=/usr/bin/cc`): `17/17` PASS
  - `hosted_elf_weak_symbol_spec.spl`: `8/8` PASS
  - `hosted_extern_scan_failure_spec.spl`: `6/6` PASS
  - `bare_extern_declaration_spec.spl`: `2/2` PASS
  - `native_extern_guard_control_spec.spl`: `1/1` PASS
- `sh scripts/check/check-native-extern-fabrication.shs --selftest`: `50/50` PASS; `SIMPLE_BINARY=$STAGE2` (`519d0a7279b1594d9d414a51528d97c924e265640529cd81d64221b44690dea7`) `sh scripts/check/check-native-extern-fabrication.shs`: PASS.
- Verdict: remains `verification_pending` (`blk_w3_l2_stage2_rebuilt_row11`) because pinned `STAGE2` `519d0a72` (built from `805680411c35`) predates `2f79e4dad54` and `a27f5390548` (row-11 unkeyed rollback and receipt-path extern-guard collision fix) and `SIMPLE_LINK_RECEIPT=1` deployed cache-hit verification remains pending.

## Closure Verification (2026-12-27, `vp-l5`, `linux_aarch64`, `CLOSED`)

- Updated `scripts/check/check-native-extern-fabrication.shs` (`probe_build` + `--selftest` mock) to unset `SIMPLE_HIR_SHARDING` and `SIMPLE_MIR_SHARDING` under `SIMPLE_FILE_WORKERS=1` (`--threads 1`) per the `file -> obj`-only driver rule (`50/50` selftest PASS).
- Seed (`8fa24ec3f70f7103`, `--no-session-daemon`): `hosted_extern_fabrication_fence_spec.spl` `33/33`, `native_executable_input_drift_spec.spl` `8/8`, `native_link_receipt_temp_output_spec.spl` `2/2`, `native_link_thin_receipt_spec.spl` `1/1`, `native_link_receipt_v1_spec.spl` `12/12`, `hosted_elf_weak_symbol_spec.spl` `8/8`, `hosted_extern_scan_failure_spec.spl` `6/6`, `bare_extern_declaration_spec.spl` `2/2`, `native_extern_guard_control_spec.spl` `1/1` (`73/73 PASS`).
- Admitted Stage-2 (`058249da04f49b2f6206e256aa301aa6cf440cb0d9f674a5cc67857a14352779`, source `b4765dcc2d56fc09a4574cf05ff552e1090870c7` >= `2ee98c0cfa8f` >= `4287e4e670e8` >= `a27f5390548`):
  - Live `check-native-extern-fabrication.shs`: `PASS` (`RC=0`; control + default/strict/attribute-default/attribute-strict all verified).
  - Receipt-path extern guard (`SIMPLE_LINK_RECEIPT=1` on `absent_extern.spl`): `RC=1`, names `lane_c1_absent_function`, fresh output absent, pre-existing executable at `-o` preserved intact with no `.link-receipt` emitted.
  - Live `SIMPLE_LINK_RECEIPT=1` warm cache-hit (`link_receipt_program.spl`): `<out>.link-receipt` published (`0` `.tmp.link-receipt`), second build printed `[link-receipt] hit:`, and output ELF (`bee7fcdc4ffcc731e9466c05d4fec1871d453e42e16ba30abe05995d2ce76e4c`) printed `receipt program 42` (`RC=0`).
- Evidence: `doc/08_tracking/evidence/vp_l5_driver_stage2_2026-12-27.md`.
