# MIR loses named owner on a chained method result

Status: CLOSED (P1). Source workaround removed (`span.spl:116`); unit/prevention specs and ARM64 native checks pass.

Producer1fcd9a20 (compiler873ea2e4), frozen29223ded5Postgresclosure, normal
LLVM12jobs: HIR has zero fatal records; MIR fails with unresolved method
`equals` at common/bytes/span.spl116. The expression
`self.slice(0, prefix.span_len).equals(prefix)` calls declared ByteSpan methods,
and `slice` explicitly returns ByteSpan. No Postgres binary is produced.

Workaround: bind exactly that sliced result to a typed ByteSpan local before
calling equals. The guard, slice arguments, equality implementation, values,
and public API remain unchanged. Tag links this bug; no recovery commit is
claimed. Remove workaround only after the original chain compiles and runs.

Three value scenarios/five assertions cover offset spans, unequal/longer
prefixes, and empty prefix boundaries. Native original and typed fixtures
under test/fixtures/compiler/chained_named_receiver_owner provide the direct
reproduction and three runtime checks. All executable qualification is pending.
The permanent compiler owner must retain the declared result type of a nested
method call, with an adjacent negative unknown-method rejection regression.

Second source workaround candidate: retain an explicit typed ByteSpan receiver before slice as well as the typed result; actual first result-only variant generated string-slice calls and failed its first equality check despite a nonempty object and successful link. Receipt `/home/ormastes/simple-phase4-web-a0-parallel-20261010/leaf-fixtures/typed-span/evidence.json`; disassembly diagnosis adjacent. New receiver candidate UNEXECUTED; original valid chained control remains unchanged.

Receiver/input/result annotation candidate `df4abc1a2` also fails actual runtime: object16696B, link0, run1, emitted string-slice callee remains wrong. No recovery claimed. Permanent compiler dispatch repair is required; no further unchanged source spelling retries.

**Revalidated 2026-11-02: still plausible because OPEN. Tagged source workaround and regressions AUTHORED_UNEXECUTED; no merged fix commit with a passing regression is cited in this doc.**

**2026-11-03 triage (groupB):** a single-module MIR lowering of the same shape
(`self.slice(0, p.span_len).equals(p)` on a struct with `[u8]` data) dispatches to
`Struct.slice` / `Struct.equals` with no `spl_str_slice` (spec
`test/unit/compiler/mir/chained_named_receiver_owner_spec.spl`, passing). The failure
therefore needs the cross-module closure (`common.bytes.span` imported into the
Postgres build): the inner `slice` resolves as `resolution_is_unresolved` and falls
into the erased text-slice fallback at `method_calls_literals.spl:3702`. Needs a
stage3 multi-module repro; workaround retained.

**2026-11-03 (sonB): deferred, concrete blocker.** Single-module spec passes (see groupB triage); failure is cross-module: inner `self.slice(..)` resolves Unresolved and the result local carries no struct owner, so `.equals` is unresolved. Candidate fix site: after the inner call is lowered in `method_calls_literals.spl` (~3640-3700), record the callee HIR return type (ByteSpan) on the result local (`local_hir_type`) so the outer call finds its owner. Needs a multi-module (common.bytes.span + importer) repro under stage3 to write the failing spec; not safe to edit blind.

**2026-11-03 (lane-chained-owner): fix implemented, verification pending.**
`receiver_declared_or_result_type` (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:2173`)
now falls back to the inner MethodCall/Call expression's own nominal (`Named`) HIR
type when the result local has no remembered HIR type (the cross-module provider
case). The unresolved-arm owner recovery (~line 4685) therefore finds `ByteSpan`
for `self.slice(0, n).equals(p)`. Unit regression: second `it` in
`test/unit/compiler/mir/chained_named_receiver_owner_spec.spl` (returns nil on old code).
Repro: `bin/simple test test/unit/compiler/mir/chained_named_receiver_owner_spec.spl`
on a full checkout; then native-build `test/fixtures/compiler/chained_named_receiver_owner/original/main.spl`
with a stage3 built from this tree and confirm MIR has no unresolved `equals`, the
binary runs rc=0, and remove the span.spl:116 workaround.

## 2026-12-17 Verification Update (CLOSED, Linux ARM64)

Verified on `linux_aarch64` (`1b2a8358d5b1af9cfb5c8f779d744de83a12e4c7`):
- `src/lib/common/bytes/span.spl:116` already uses direct `self.slice(0, prefix.span_len).equals(prefix)` (workaround removed).
- `test/01_unit/compiler/mir/chained_named_receiver_owner_spec.spl`: `4 total, 4 passed, 0 failed` (`simple-seed-tip test --no-session-daemon`).
- `test/01_unit/compiler/mir/chained_named_receiver_owner_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`simple-seed-tip test --no-session-daemon`).
- Stage-2 native ARM64 LLVM & Cranelift ELFs (`stage2-admitted-9320c88e/simple native-build`):
  - `test/fixtures/compiler/chained_named_receiver_owner/original/main.spl`: Cranelift (`79060e05eedcf2014c73b76de3e312ff693f2b41a40133119df579cfc6187d2a`, `exit=0`) and LLVM (`ee682d234d6b448a1d202ec8897a108df0f6a3ed46e9cea82768cdbc548b5e83`, `exit=0`).
  - `test/fixtures/compiler/chained_named_receiver_owner/typed/main.spl`: Cranelift (`eae33048539b790e49a63e69787e70d04dd012793caf4a3ddb4d5c876a61d897`, `byte-span-prefix-owner-ok`, `exit=0`) and LLVM (`6e7d0eb6756084e3954403de09cadc641bc9b3329f77f337864f6c2ef8e1a90c`, `byte-span-prefix-owner-ok`, `exit=0`).
  - `test/fixtures/compiler/chained_named_receiver_owner/parsed_positive/main.spl`: Cranelift (`9c3aa5c46b0e4de0b62c103d2118a32feed2ef6c699f53fab3c6d55852fb437f`, `chained-owner-receiver-once`, `exit=0`) and LLVM (`973121442d363347a3a530d240496e4c356a3fb1c427c22023badbfcf80163ea`, `chained-owner-receiver-once`, `exit=0`).
  - `test/fixtures/compiler/chained_named_receiver_owner/parsed_unknown/main.spl`: rejected at MIR lowering (`failed module: FAILED ...parsed_unknown.main`, exit 1).
