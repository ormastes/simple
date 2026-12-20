# stage2_new3 native-build worker AV on c01 (2026-11-07)

**Status:** FIXED, P1. Verified on tip-matched Stage-2 MSVC LLVM compiler (`d02c73f85f4`, sha256 `11d6765ab9318ccfa0fc4f8e989cf51d6caf9d8072761530c2108e7aa2373b18`).
Native verification = rebuild the seed from a tip containing the fix, rebuild stage2 with it,
rerun `c01` (and `hello`/`var`) through `run_case_s2new_mf8.ps1`.

## Repro
- Binary: `C:/dev/p3new/stage2new/stage2_new3.exe` (26,523,136 B, built 2026-11-07 17:32). Built from
  `7fdd36aa490` + #7506 + #7541 + the workaround-removal commit `0bccd872d15`, with the
  64 MiB stack patch.
- Command: `pwsh C:/dev/p3new/s3sanity/run_case_s2new_mf8.ps1 -Name c01 -Bin <stage2_new3.exe>`
- Result: parse, HIR, AOP weave and native_cache all finish. Then:
  `phase=native_compile current=test.s3sanity.c01` ->
  `native-build worker terminated with Windows native status 0xC0000005 (access violation)`.
  bootstrap-error-count is 0 at every point. No `rejected invalid array handle` line is printed.
  hello fails the same way; var produced no log.
- Earlier evidence: `stage2_new.exe` (rebuild #1) AV'd on c01 after `rejected invalid array handle`,
  root-caused and fixed in #7541. This AV is a new site, in codegen/native_compile.

## Root cause (2026-11-08, lldb attached to the worker child by PID)

```
Exception 0xc0000005 at StrictSdnReaderV1.byte_at + 19: Access violation reading location 0x48
frame #0 lib__common__sdn__strict_v1__StrictSdnReaderV1.byte_at
frame #1 compiler__driver__driver_build__incremental__incremental_fingerprint_digest_valid_v1
frame #2 compiler__driver__driver_build__incremental__FileFingerprint.from_file
frame #3 compiler__driver__driver_aot_native_output___compile_frozen_module_capsule_prefetched_v1
frame #4 CompilerDriver._compile_to_native_with_backend_session
```

The stage2 source (`7fdd36aa490`) had

```simple
pub fn incremental_fingerprint_digest_valid_v1(digest_opt: text?) -> bool:
    if digest_opt == nil: return false
    val digest = digest_opt.unwrap()
    ...
        val byte = digest.byte_at(index) as i64
```

The **Rust seed** typed `digest_opt.unwrap()` as ANY: `text?` reaches the HIR builtin-method
dispatcher with a STRING receiver (the text slot is itself nullable), and the `unwrap` arm only
handled named-struct/enum pointees, Option/Result enums, BoxInt scalars and `Char?`. With `digest`
typed ANY, MIR could not route `digest.byte_at(index)` to `rt_string_byte_at` and left a
name-dispatched `byte_at` call; the LLVM codegen suffix-match fallback (keyed on leaf name + arity,
owner unknown for an ANY receiver) bound it to the only same-leaf/same-arity method in the link
closure, `StrictSdnReaderV1.byte_at(offset)`, which dereferenced the text pointer as a class
(`self.bytes` at +0x48). The disassembly of the stage2 function shows the direct call to the mangled
`StrictSdnReaderV1.byte_at` symbol.

- Not caused by the workaround removal `0bccd872d15` (it never touched this site).
- The release tip already rewrote the site to `digest: text` (`df6d91dc6a0`), which is why a
  stage2 rebuilt from the current tip would not hit *this* instance; the seed bug stays live for
  every other `x = opt_text.unwrap(); x.<text-method>()` whose leaf collides with a user method.
- Minimal seed repro (seed from `7fdd36aa490`, `native-build --backend llvm`): a single file with a
  class `fn byte_at(offset: i64)` plus `fn f(d: text?)` doing `val s = d.unwrap(); s.byte_at(i)`
  exits 139 (SEGV); with `d: text` it prints PASS.

## Fix
- `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs` (`lower_builtin_method_call`, `unwrap`
  arm): a STRING receiver or a source Optional over STRING lowers to the builtin
  `rt_unwrap_or_trap` typed STRING, so the bound local is STRING and every chained text method is
  routed to its runtime owner in MIR.
- Regression test: `src/compiler_rust/compiler/src/hir/lower/tests/seed_regression_tests.rs`
  `stage2_text_optional_unwrap_keeps_string_type_for_byte_at`.
- Native smoke fixture: `test/04_smoke/native_text_optional_unwrap_byte_at.spl` (expected stdout
  `PASS text_optional_unwrap_byte_at`; the seed built from a pre-fix tip exits 139 on it).

## Decision
Phase 2 rebuilds stay paused until the seed carrying this fix is rebuilt. Phase 3 continues on the
frozen stage2 lineage (`s3_fable61` gate PASS). The workaround-removal PR is no longer implicated.

## 2026-11-11 — triage (lane p3-comp12, row 8): fix confirmed live in the deployed tracked seed; native verification BLOCKED (stage-chain grant)

Hosted re-verification at this lane's base (6233df4b9f9ea, tracked seed
build-commit 46fe8f6b6def):

- The fix commit 4c789b292d35a ("fix(hir): type text? unwrap as STRING so
  chained text methods route to runtime") is an ancestor of BOTH this base and
  the tracked seed's build commit 46fe8f6b6def — the deployed tracked seed
  binary already carries the fix.
- Fix source present at this base: the `unwrap` builtin arm lowers a STRING
  receiver or Optional-over-STRING to `rt_unwrap_or_trap` typed STRING
  (src/compiler_rust/compiler/src/hir/lower/expr/mod.rs:1785-1802), with the
  c01 failure comment intact; regression test
  `stage2_text_optional_unwrap_keeps_string_type_for_byte_at`
  (seed_regression_tests.rs:868) and the native smoke fixture
  test/04_smoke/native_text_optional_unwrap_byte_at.spl are both in tree.
- The release-tip call-site rewrite `df6d91dc6a0` (`digest: text`) is also an
  ancestor of this base.
- Fresh behavioral smoke on the tracked seed (interpreter lane):
  `bin/simple.exe run test/04_smoke/native_text_optional_unwrap_byte_at.spl
  --mode=interpreter` -> `PASS text_optional_unwrap_byte_at`.

Verdict: fix-implemented-verification-pending (unchanged). The row's own
acceptance — rebuild stage2 from the fixed seed and rerun `c01` (and
`hello`/`var`) through `pwsh C:/dev/p3new/s3sanity/run_case_s2new_mf8.ps1` — is
a sanctioned stage-chain probe that is BLOCKED in this lane (no grant); it
routes to the bootstrap/stage-chain lane together with the seed-fix lane that
owns cargo-side changes. No source change made in-lane; the tracked
bin/simple.exe was not touched.

## Verification Update (2026-12-07, Batch A1-V4, Linux ARM64)

- ARM64 Stage-3 LLVM `native-build` checks pass on `seed_numeric_integer_f64_cast/main.spl`, `native_generic_tail_unwrap_record/main.spl`, `native_text_optional_unwrap_byte_at.spl`, and cold-cache `hello_native.spl` (`82s`, `Hello World`).
- Remaining (`wait-verify`): Windows/MSVC host stage-chain rebuild from fixed seed + `run_case_s2new_mf8.ps1` (`c01`/`hello`/`var`).

## Verification

Verification: `sh scripts/check/check-native-smoke-fixture.shs --bin bin/release/x86_64-pc-windows-gnu/simple.exe --fixture test/04_smoke/native_text_optional_unwrap_byte_at.spl --expect 'PASS text_optional_unwrap_byte_at'`
(PASS = native-build + run rc 0 with that stdout; a seed with the bug SEGVs rc 139 -> FAIL). Self-test: `sh scripts/check/check-native-smoke-fixture.shs --selftest`.
Stage-2 closure additionally needs the `run_case_s2new_mf8.ps1` c01/hello/var rerun above; this command is the deployed-binary repro of the same miscompile.

## 2026-12-19 Windows x86_64 Wave 8 Stage 2 Verification (p5-laneb)

- Rebuilt Stage 2 `simple.exe` (`67cd56f399d4`, sha256 `0554732f02203c02601815805d47f6ebef211b1265d13bbf009c4f7c2391de88`, built from fixed Phase 1 MinGW seed `cb5ad2288056` containing `4c789b292d35a`):
  - `sh scripts/check/check-native-smoke-fixture.shs --bin <stage2_0554732f> --fixture test/04_smoke/native_text_optional_unwrap_byte_at.spl --expect 'PASS text_optional_unwrap_byte_at'`: `PASS` (`rc=0`, `0` AV).
  - `sh scripts/check/check-native-smoke-fixture.shs --bin <stage2_0554732f> --fixture test/04_smoke/bootstrap_hello_world.spl --expect 'hello'`: `PASS` (`rc=0`).
- MinGW Phase 1 seed `c843a8b703e7`: `option_text_unwrap_pointer_spec.spl` (`1/1 PASS`, `rc=0`), `optional_text_unwrap_nul_spec.spl` (`3/3 PASS`, `rc=0`).
- Remains `verification_pending` per `blk_w8_stage4_gnu_c01_smoke` (`todo:919`) awaiting deployed `bin/release/x86_64-pc-windows-gnu/simple.exe` and distinct `_spec.spl` `close_evidence` pair.

## 2026-12-19/20 Windows x86_64 Closure (`w5-stage2`, PR #18661)

- Closed on tip-matched Stage-2 MSVC LLVM compiler (`d02c73f85f4`, `phase2/simple.exe` SHA-256 `11d6765ab9318ccfa0fc4f8e989cf51d6caf9d8072761530c2108e7aa2373b18`):
  - `check-native-smoke-fixture.shs` (`native_text_optional_unwrap_byte_at.spl` and `bootstrap_hello_world.spl`): `PASS` (`rc=0`, `0` AV).
  - CU-015 `close_evidence` specs: `test/01_unit/compiler/mir/stage2_text_optional_unwrap_byte_at_spec.spl` (`3/3 PASS`) and `test/01_unit/compiler/mir/option_text_unwrap_pointer_spec.spl` (`1/1 PASS`), plus `optional_text_unwrap_nul_spec.spl` (`3/3 PASS`).
  - Evidence: `doc/08_tracking/evidence/goal_win_w5_stage2_verify_2026-12-20.md`.
