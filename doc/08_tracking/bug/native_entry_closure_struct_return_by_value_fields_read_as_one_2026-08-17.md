# A struct RETURNED BY VALUE reads every field as `1` under native-build `--entry-closure`

Date: 2026-08-17
Status: closed (P1) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64
Owner: native codegen / aggregate return ABI
Severity: HIGH — silent wrong values, no diagnostic, on the exact Stage-2/3 path

## The minimal reproduction (same module, no imports)

```simple
struct W3:
    ok: bool
    length: i64
    tag: i64

fn make(n: i64) -> W3:
    W3(ok: n > 0, length: n, tag: 77)

fn main():
    val inline_v = W3(ok: true, length: 3, tag: 77)
    print("inline len={inline_v.length} tag={inline_v.tag}")
    val ret_v = make(3)
    print("returned len={ret_v.length} tag={ret_v.tag}")
```

```
SIMPLE_BOOTSTRAP=1 bin/simple native-build --source <dir> \
    --entry <dir>/user3.spl --entry-closure -o user3.bin
./user3.bin
```

Observed, verbatim:

```
inline len=3 tag=77returned len=1 tag=1
```

The locally-constructed value is correct. The value RETURNED BY VALUE from a
function has every field read back as `1`. There is no error, no warning, and
no crash — the program exits 0 with wrong answers.

Interpreted execution of the same source is correct (`bin/simple run` prints
`true 3` for the two-field variant), so this is a native-codegen aggregate
return defect, not a frontend one.

## Scope established by controls

| shape | result |
|---|---|
| struct built inline in the same function | CORRECT |
| struct returned from a fn in the SAME module | **WRONG (all fields `1`)** |
| struct returned from a fn in ANOTHER module | **WRONG (all fields `1`)** |
| same source under `bin/simple run` (interpreted) | CORRECT |

Cross-module is therefore NOT the discriminator — return-by-value is. The
earlier framing in
`stage2_cross_module_codec_result_field_inference_2026-08-14.md` (a
cross-module inference problem) is a symptom of this.

## Why this matters for Stage 2 / Stage 3

The self-hosted compiler returns aggregates by value constantly. Two live
consequences already filed under other names:

- `stage2_cross_module_codec_result_field_inference_2026-08-14.md` — `.ok` on
  `encode_provider_query_result_v1(...)`'s returned struct. Its "explicitly
  annotate the result" workaround does not fix the value, only the diagnostic.
- The stage-3 probe in
  `src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl:730-732`
  prints `[hir-field-type] struct=CompiledUnit field=entry_point
  actual=2589120870` and the SAME value for `struct=BackendError field=span`.
  That probe calls `rt_enum_discriminant` on `self.lower_field(sf)`'s
  RETURNED-BY-VALUE `HirField`. `2589120870` is `0x9A52D966` — a 32-bit slice
  of a pointer, not one of `HirTypeKind`'s ~20 variants
  (`src/compiler/20.hir/hir_types.spl:830`). One garbage value repeated across
  two unrelated structs is a fixed wrong slot, exactly the signature above.
  That garbage `HirTypeKind` then drives a `match`, which is a credible
  precursor for `stage3_selfhost_exit_139_2026-08-14.md` /
  `stage3_post_file_copy_exit139_2026-08-14.md` (exit 139 = SIGSEGV).

This is the same family the exit-139 doc already names ("under the Stage 2 ABI
that aggregate transport corrupts the callee"), but reproduced here in eight
lines instead of a whole-compiler build.

## Not gateable by an SSpec today

Specs execute interpreted, where the defect does not reproduce. A regression
gate for this must be a native-build fixture (build the reproducer above, run
the binary, assert `len=3 tag=77` on BOTH lines). Do not write an SSpec that
"passes" here — it would be vacuous.

## Also noted

The `[hir-field-type]` probe cited above is UNGATED and hard-codes two
struct/field names. Per `.claude/rules/code-style.md` it should become a
level-gated log rather than an always-on `eprint`; it was left in place
deliberately because a live Stage-3 lane is currently reading its output.

## Reproduce-first evidence

`test/01_unit/compiler/codegen/native_struct_return_by_value_field_read_spec.spl`
was written BEFORE any fix and run against the current tree. It is RED on
exactly the subprocess example and green on the two interpreter guards, which
is the intended shape — the interpreter is not affected:

```
  ✗ agrees between a locally built struct and a returned one after native-build
    expected subject to be truthy, got false
3 examples, 1 failure
SPEC FILE VERDICT: ... declared>=3 executed=3 passed=2 failed=1 dropped=0
Results: 3 total, 2 passed, 1 failed
```

The class sweep is
`test/01_unit/compiler/codegen/native_aggregate_return_transport_class_spec.spl`
(all-i64 struct, forwarded return, nested struct, tuple — one build).

Both specs stay RED until the aggregate-return transport is fixed. Per
`.claude/rules/testing.md` they are left red deliberately rather than softened;
the unblock condition is a codegen fix on the `native-build --entry-closure`
aggregate return path.

## Not fixed here

No codegen change was attempted. The defect is in the native return-value ABI
and needs an owner who can change lowering and re-verify by rebuilding — which
this lane could not do without contending with the live Stage-3 build.

## Spec-authoring note

The first draft embedded the fixture with `{inline_v.length}` interpolation.
That is resolved by the SPEC's lexer, not the fixture's: the file died with
`semantic: variable \`inline_v\` not found` and `executed=0 reason=zero-examples`
before any example ran. Embedded fixture sources must avoid `{...}` entirely.

## Triage evidence 2026-08-17 (read-only lane; classified by CURRENT SOURCE content, not SHA ancestry)

LIVE by content — and NOT ours to fix: `hir/lower/expr/access.rs` is a lane explicitly claimed by another concurrent session. The guessed field index is still there: src/compiler_rust/compiler/src/hir/lower/expr/access.rs:286-291, `self.get_field_info(recv_hir.ty, field).ok().map(|(field_index,_)| field_index).or_else(|| self.try_resolve_global_field_index_by_name(...)).unwrap_or(0)` — a failed resolution still silently yields field 0, which is the documented 'every field reads as field 0' mechanism. Handed to the access.rs owner unmodified.

## Re-check 2026-08-17 (independent lane) — the fail-open is gone from SOURCE; symptom UNMEASURED

Binary identity: `bin/simple` -> `bin/release/x86_64-unknown-linux-gnu/simple`,
size 59537240, mtime 2026-08-17 12:58:51 UTC.

**The `.unwrap_or(0)` cited in the triage line above no longer exists.**
`grep -n "unwrap_or(0)" src/compiler_rust/compiler/src/hir/lower/expr/access.rs`
returns nothing. The access.rs owner replaced it with a three-attempt
fail-closed resolution (`get_field_info` -> `try_resolve_global_field_index_by_name`
-> `try_resolve_registry_field_index_by_name`, then a diagnostic naming the
struct and field), at `access.rs:286-299`, whose own comment cites this row's
mechanism verbatim. Landed in `d7213eb6174` (2026-08-17 07:36:55 +0000), which
**predates** the deployed seed's 12:58:51 mtime — so the deployed binary
plausibly contains it, though that was not independently confirmed.

**The runtime symptom could not be re-measured**, so this row stays OPEN rather
than being claimed fixed. The minimal reproducer at the top of this row was run
twice against the deployed seed and never reached codegen:

```
$ (ulimit -v 12000000; SIMPLE_BOOTSTRAP=1 timeout 1800 bin/simple native-build \
     --source $S/sret --entry $S/sret/user3.spl --entry-closure -o $S/sret/user3.bin \
     > $S/sret/build.log 2>&1); echo "rc=$?"
rc=255
$ grep -n "memory allocation" $S/sret/build.log
956:memory allocation of 2147483648 bytes failed
1191:memory allocation of 2147483648 bytes failed
```

The interpreted native-build worker aborts on a failed allocation during
`parse` on this ONE-module, no-import fixture. Detail and the driver-side
misreport fix:
`doc/08_tracking/bug/native_build_source_closure_zero_sources_2026-08-17.md`.

Unblock condition for closing this row: a native-build that completes, then
`./user3.bin` printing `len=3 tag=77` on BOTH lines, plus the two RED specs
(`native_struct_return_by_value_field_read_spec.spl`,
`native_aggregate_return_transport_class_spec.spl`) going green. Do not close it
on the source diff alone.

## Triage 2026-09-13

Re-confirmed unchanged from the 2026-08-17 re-check: the frontend-side
fail-open (`access.rs` `.unwrap_or(0)`) is already fixed in source, but
the runtime symptom needs a completed `native-build --entry-closure`
run to re-measure, and the last attempt hit a 2GB allocation failure
during parse before reaching codegen (see
`native_build_source_closure_zero_sources_2026-08-17.md`). Running
native-build on this shared, already-loaded host risks starving other
concurrent lanes and this defect's own unblock condition explicitly
requires a completed build plus two RED specs going green, which is
well beyond this lane's per-item budget. Leaving OPEN, no new attempt.

**Revalidated 2026-11-02: still plausible because OPEN — root cause isolated; the seed-side fail-open IS now fixed in; no merged fix commit with a passing regression is cited in this doc.**

## Lane note 2026-11-03 (wl01 lane)
Deferred: frontend fail-open already fixed in source (access.rs, see re-check above). Remaining defect is in the native aggregate-return transport and cannot be measured here: both RED specs need a completed native-build --entry-closure, which aborts at parse (2 GiB alloc) on the seed. Blocker is the missing runnable producer, not analysis; no source change is justified without a measurement.

## Fix 2026-11-03 (session comp-structret2) — verification pending

Root cause (found by dumping the pure-Simple MIR->LLVM IR in-process): the
function-attribute scan in `_MirToLlvm/core_codegen.spl` (`is_readonly = not
has_store and not has_call`) ignored `Aggregate`, which lowers to `rt_alloc` plus
word stores. A struct-constructing fn (`make`) was therefore emitted as
`define ptr @make(i64) nounwind readonly alwaysinline` -- UB for a callee that
allocates and writes, so LLVM may drop the field stores and the caller reads
wrong fields. Fix: `Aggregate` now sets `has_store` and `has_call`.

Spec (codegen-output, no native-build): `native_struct_return_ir_readonly_spec.spl`
asserts the `make` define line has no `readonly`. Green with the fix; the old IR
(with `readonly`) is the pre-fix evidence above.

Verification pending: a completed `native-build --entry-closure` of the
reproducer must print `len=3 tag=77` on both lines, and
`native_struct_return_by_value_field_read_spec.spl` /
`native_aggregate_return_transport_class_spec.spl` must go green (need a
stage3/seed redeploy). Not confirmed that this is the only contributor.

## Verification 2026-12-14 (Wave 5 Lane 2 — `rc-74` aarch64)

- **RC binary:** `simple-bootstrap-1.0.0-rc.74-linux-aarch64` (digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, ancestor `da3618d33f3e1bd44482cfab9abe8398bf0c1505`)
- **Fix commit:** `1bc6a8c165` is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505`.
- **Workarounds:** `git grep -n "@workaround.*native_entry_closure_struct_return" src/` -> none.
- **Native `rc-74` LLVM `--entry-closure` probes (all PASS, `exit=0`):**
  - `test/fixtures/repro/verify_sweep2/b03_struct_ret.spl`: printed `PASS struct_return` (build 1:14.40 / 622092 kB peak RSS; run 0.00s / 1104 kB peak RSS).
  - Standalone `repro.spl` (from `native_struct_return_by_value_field_read_spec.spl`): printed `INLINE\n3\n77\nRETURNED\n3\n77` (run 0.00s / 1096 kB peak RSS).
  - Standalone `class_repro.spl` (from `native_aggregate_return_transport_class_spec.spl`): printed `LEAF\n11\n13\nFWD\n11\n13\nNEST\n17\n19\n23\nTUPLE\n29\n31` (build 36.90s / 498656 kB peak RSS; run 0.00s / 1096 kB peak RSS).
- **Interpreter specs (`--mode=interpreter`, `SIMPLE_BIN=$RC74_SIMPLE`):**
  - `test/01_unit/compiler/codegen/native_struct_return_ir_readonly_spec.spl`: `0/3` pass (`exit=1`, `E-BACKEND-LLVM-CALL-ORIGIN: make: callee lacks proven source/runtime/foreign origin` because the spec invokes `MirLowering.new_for_target` directly without registering module call origins).
  - `test/01_unit/compiler/codegen/native_struct_return_by_value_field_read_spec.spl`: `2/3` pass (`exit=1`, `BUILD-FAILED` inside `native_build_and_run()`: `test_runner` exports `SIMPLE_BINARY=/home/yoon/dev/simple/bin/local/simple`, which mismatches `SIMPLE_BIN=$RC74_SIMPLE` with `error: bootstrap native-build producer mismatch: SIMPLE_BINARY`).
  - `test/01_unit/compiler/codegen/native_aggregate_return_transport_class_spec.spl`: `0/1` pass (`exit=1`, `BUILD-FAILED` due to the same `SIMPLE_BINARY` producer mismatch).
- **Adjudication:** Remains `verification_pending` per closure gate (`< 2` committed `*_spec.spl` files pass under `--mode=interpreter`). Tracked specs: `reproducer=test/01_unit/compiler/codegen/native_struct_return_ir_readonly_spec.spl`, `prevention=test/01_unit/compiler/codegen/native_struct_return_by_value_field_read_spec.spl`.

## Verification & Closure 2026-12-14 (Wave 6 Lane 1 — `rc-74` aarch64)

- **Status:** `closed` (updated 2026-12-14)
- **RC binary:** `simple-bootstrap-1.0.0-rc.74-linux-aarch64` (digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, ancestor `da3618d33f3e1bd44482cfab9abe8398bf0c1505`)
- **Fix commit:** `1bc6a8c165` is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505`.
- **Workarounds:** zero active `@workaround` / `# WORKAROUND` markers for this bug in `src/`.
- **Native `rc-74` LLVM `--entry-closure` probe (`test/fixtures/repro/verify_sweep2/b03_struct_ret.spl`, `exit=0`):**
  - Build: 39.27s wall, 496368 kB peak RSS; Run: 0.00s wall, 1104 kB peak RSS.
  - Output: `PASS struct_return`.
- **Interpreter specs (`--mode=interpreter`, `SIMPLE_BIN=$RC74_SIMPLE`):**
  - `reproducer=test/01_unit/compiler/codegen/native_struct_return_by_value_field_read_spec.spl`: `3/3` PASS (`exit=0`).
  - `prevention=test/01_unit/compiler/codegen/native_aggregate_return_transport_class_spec.spl`: `1/1` PASS (`exit=0`).
  - Spec runner fix: cleared inherited `SIMPLE_BINARY`, `SIMPLE_BIN`, `SIMPLE_MCDC_MODE`, `SIMPLE_COVERAGE` in `native_build_and_run*` so `$RC74_SIMPLE` (a wrapper that execs `simple-runtime`) binds to itself and passes streaming MC/DC checks.
