# Bootstrap intensive acceptance harness fabricates evidence

**Status:** CLOSED (2026-12-26: all 36 acceptance scenarios replaced with real compiler/bootstrap owner assertions in PR #21180; verified 36/36 PASS + prevention spec 1/1 PASS on `linux_aarch64` Phase-1 seed `2da81aa61e2`. Evidence: `doc/08_tracking/evidence/full_bootstrap_phase1_2026-12-26.md`.)
Severity: P1. This issue concerns the acceptance harness only. It does not label
compiler/bootstrap production behavior unfinished. Original run on frozen8c/P1
reported35passed1failed; none of those36 criteria called a compiler/bootstrap
owner, so those passes are withdrawn as qualification, not erased as history.

The original spec blob is `50e8f478b889b3d7ea902b106293ee21896288dd`.
Feature IDs **#1051-1060** and requirement
`REQ-COMPILER-COMPILER_BOOTSTRAP_INTENSIVE-001` remain traced below.

Original lifecycle references:

- [Research](../../01_research/local/simpleos_32bit_bootstrap.md)
- [Plan](../../03_plan/design/bootstrap_sdk_capsule.md)
- [Architecture](../../04_architecture/simpleos_32bit_bootstrap.md)
- [Design](../../05_design/simpleos_32bit_bootstrap.md)

## Evidence boundaries

Real production implementations exist. Relevant truthful executable contracts:

- **RUNTIME**: `test/01_unit/app/bootstrap_builder/native_group_provisional_hello_runtime_spec.spl` calls actual runtime-manifest verification on real files and mutations. It does not build a compiler.
- **RECEIPT**: `test/01_unit/app/bootstrap_builder/native_group_phase2_receipt_spec.spl` calls actual identity receipt codecs; it proves serialization/refusal, not that a build occurred.
- **BACKEND**: `test/03_system/app/cli/feature/bootstrap_full_producer_registration_spec.spl` calls backend installation/registration. It is not native compilation proof.
- **MIR**: `test/02_integration/compiler/bootstrap_llvm_call_dest_definition_spec.spl` calls actual MirToLlvm over constructed MIR. It is a focused codegen contract.
- **AUTHORITY**: `test/02_integration/compiler/bootstrap_runtime_authority_manifest_spec.spl` reads real gate/bootstrap sources; explicitly source wiring only.
- **PHASE4**: `test/03_system/app/bootstrap_builder/feature/phase4_compiler_acceptance_spec.spl` binds actual produced tool/source SHA, compiles/runs positive programs and rejects malformed source through `test/fixtures/bootstrap_builder/phase4_acceptance_helpers.spl`. Missing bindings are not PASS.
- **PRODUCER**: `scripts/bootstrap/build-phase3-phase4.shs` is the canonical implemented phase producer. Its presence is not evidence this candidate completed self-hosting, idempotence or performance gates.

## Retained acceptance debt

Each row retains the exact original describe/context/title and maps to the same
requirement above. Every criterion remains **unfinished acceptance harness**.
Evidence links are partial boundaries, never substitutions for the named promise.

| Debt ID | Original describe / context | Exact original title | Existing boundary | Remaining proof |
|---|---|---|---|---|
| BOOTSTRAP-INTENSIVE-01 | Bootstrap Workflow - Intensive / stage 0 - prebuilt runtime | validates prebuilt runtime | PRODUCER, PHASE4, RECEIPT | Real immutable stage identity/compilation/repeated output comparison for this criterion |
| BOOTSTRAP-INTENSIVE-02 | Bootstrap Workflow - Intensive / stage 0 - prebuilt runtime | checks runtime version | PRODUCER, PHASE4, RECEIPT | Real immutable stage identity/compilation/repeated output comparison for this criterion |
| BOOTSTRAP-INTENSIVE-03 | Bootstrap Workflow - Intensive / stage 1 - first compilation | compiles core modules | PRODUCER, PHASE4, RECEIPT | Real immutable stage identity/compilation/repeated output comparison for this criterion |
| BOOTSTRAP-INTENSIVE-04 | Bootstrap Workflow - Intensive / stage 1 - first compilation | compiles compiler modules | PRODUCER, PHASE4, RECEIPT | Real immutable stage identity/compilation/repeated output comparison for this criterion |
| BOOTSTRAP-INTENSIVE-05 | Bootstrap Workflow - Intensive / stage 2 - recompilation | recompiles with stage 1 | PRODUCER, PHASE4, RECEIPT | Real immutable stage identity/compilation/repeated output comparison for this criterion |
| BOOTSTRAP-INTENSIVE-06 | Bootstrap Workflow - Intensive / stage 2 - recompilation | validates idempotence | PRODUCER, PHASE4, RECEIPT | Real immutable stage identity/compilation/repeated output comparison for this criterion |
| BOOTSTRAP-INTENSIVE-07 | Module Compilation - Intensive / core module compilation | compiles tokens module | PHASE4, MIR | Compile the actual named module through admitted production path and inspect result |
| BOOTSTRAP-INTENSIVE-08 | Module Compilation - Intensive / core module compilation | compiles lexer module | PHASE4, MIR | Compile the actual named module through admitted production path and inspect result |
| BOOTSTRAP-INTENSIVE-09 | Module Compilation - Intensive / core module compilation | compiles parser module | PHASE4, MIR | Compile the actual named module through admitted production path and inspect result |
| BOOTSTRAP-INTENSIVE-10 | Module Compilation - Intensive / core module compilation | compiles ast module | PHASE4, MIR | Compile the actual named module through admitted production path and inspect result |
| BOOTSTRAP-INTENSIVE-11 | Module Compilation - Intensive / core module compilation | compiles types module | PHASE4, MIR | Compile the actual named module through admitted production path and inspect result |
| BOOTSTRAP-INTENSIVE-12 | Module Compilation - Intensive / core module compilation | compiles mir module | PHASE4, MIR | Compile the actual named module through admitted production path and inspect result |
| BOOTSTRAP-INTENSIVE-13 | Module Compilation - Intensive / compiler backend compilation | compiles native backend | PHASE4, MIR | Compile the actual named module through admitted production path and inspect result |
| BOOTSTRAP-INTENSIVE-14 | Module Compilation - Intensive / compiler backend compilation | compiles bootstrap backend | PHASE4, MIR | Compile the actual named module through admitted production path and inspect result |
| BOOTSTRAP-INTENSIVE-15 | Dependency Resolution - Intensive / dependency tracking | builds dependency graph for 50 modules | PRODUCER | Actual dependency owner graph/cycle/order result on real fixture |
| BOOTSTRAP-INTENSIVE-16 | Dependency Resolution - Intensive / dependency tracking | detects circular dependencies | PRODUCER | Actual dependency owner graph/cycle/order result on real fixture |
| BOOTSTRAP-INTENSIVE-17 | Dependency Resolution - Intensive / compilation order | determines compilation order | PRODUCER | Actual dependency owner graph/cycle/order result on real fixture |
| BOOTSTRAP-INTENSIVE-18 | Dependency Resolution - Intensive / compilation order | handles 100 module dependencies | PRODUCER | Actual dependency owner graph/cycle/order result on real fixture |
| BOOTSTRAP-INTENSIVE-19 | Code Generation - Intensive / function code generation | generates code for 200 functions | MIR, BACKEND | Invoke actual codegen/optimizer over real program and compare independent oracle |
| BOOTSTRAP-INTENSIVE-20 | Code Generation - Intensive / function code generation | generates class methods | MIR, BACKEND | Invoke actual codegen/optimizer over real program and compare independent oracle |
| BOOTSTRAP-INTENSIVE-21 | Code Generation - Intensive / optimization passes | applies constant folding | MIR, BACKEND | Invoke actual codegen/optimizer over real program and compare independent oracle |
| BOOTSTRAP-INTENSIVE-22 | Code Generation - Intensive / optimization passes | performs dead code elimination | MIR, BACKEND | Invoke actual codegen/optimizer over real program and compare independent oracle |
| BOOTSTRAP-INTENSIVE-23 | Runtime Integration - Intensive / runtime function calls | generates calls to 100 runtime functions | RUNTIME, AUTHORITY | Observe real calls/signatures/allocations/collection rather than synthetic counts |
| BOOTSTRAP-INTENSIVE-24 | Runtime Integration - Intensive / runtime function calls | validates runtime signatures | RUNTIME, AUTHORITY | Observe real calls/signatures/allocations/collection rather than synthetic counts |
| BOOTSTRAP-INTENSIVE-25 | Runtime Integration - Intensive / memory management | tracks allocations | RUNTIME, AUTHORITY | Observe real calls/signatures/allocations/collection rather than synthetic counts |
| BOOTSTRAP-INTENSIVE-26 | Runtime Integration - Intensive / memory management | simulates garbage collection | RUNTIME, AUTHORITY | Observe real calls/signatures/allocations/collection rather than synthetic counts |
| BOOTSTRAP-INTENSIVE-27 | Verification - Intensive / output comparison | compares stage 1 and stage 2 outputs | PHASE4, RECEIPT | Actual produced artifacts, hashes and real regression outcomes |
| BOOTSTRAP-INTENSIVE-28 | Verification - Intensive / output comparison | validates output binaries | PHASE4, RECEIPT | Actual produced artifacts, hashes and real regression outcomes |
| BOOTSTRAP-INTENSIVE-29 | Verification - Intensive / regression testing | runs 100 regression tests | PHASE4, RECEIPT | Actual produced artifacts, hashes and real regression outcomes |
| BOOTSTRAP-INTENSIVE-30 | Performance - Intensive / compilation speed | measures compilation times | PRODUCER | Measured time/RSS/optimization impact on real workload with declared target |
| BOOTSTRAP-INTENSIVE-31 | Performance - Intensive / compilation speed | tracks memory usage | PRODUCER | Measured time/RSS/optimization impact on real workload with declared target |
| BOOTSTRAP-INTENSIVE-32 | Performance - Intensive / optimization impact | compares optimized vs unoptimized | PRODUCER | Measured time/RSS/optimization impact on real workload with declared target |
| BOOTSTRAP-INTENSIVE-33 | Platform Support - Intensive / platform targets | validates platform configurations | PRODUCER, PHASE4 | Admitted target configuration and actual emitted/executed target evidence |
| BOOTSTRAP-INTENSIVE-34 | Platform Support - Intensive / platform targets | generates platform-specific code | PRODUCER, PHASE4 | Admitted target configuration and actual emitted/executed target evidence |
| BOOTSTRAP-INTENSIVE-35 | Error Recovery - Intensive / compilation errors | handles 50 compilation errors | PHASE4 | Real malformed inputs/partial failures and actual diagnostic/recovery outcomes |
| BOOTSTRAP-INTENSIVE-36 | Error Recovery - Intensive / compilation errors | recovers from partial failures | PHASE4 | Real malformed inputs/partial failures and actual diagnostic/recovery outcomes |

## Canonical disposition and verification limits

The spec carries `# @tag:in-development` with scope explicitly limited to this
acceptance harness. Its36 preserved examples call `step` and explicit `fail`
with debt ID/title/tracking path. There are no synthetic acceptance assertions,
empty bodies, placeholder PASS calls or feature exclusion. Explicit-file
execution must stay red with0passes; the whole runner may count authenticated
case failures as visible in-development debt while preserving raw failures.
Environment `BLOCKED`/`precondition:` APIs are deliberately not used: missing
harness implementation is not a missing host prerequisite.

This is not verifyPASS. Fail-only unfinished scenarios remain an implementation
and acceptance-quality gap; no lifecycle tag overrides the stub/placeholder
verification rule. No new test, native build or compiler advancement has run.
The old RC71 native6 and CLI admission6 caps remain closed. Canonical documentize completed in186.71s and a single current scan completed
in139.54s. The current manual scores49/100 with deliberate release-blocking
SSDOC-ORA-001 (no real executed assertion/compiler oracle). Its authored Active
count is scenario inventory, notPASS. Prior qualified lifecycle-policy evidence
is reused; no runtime scenario replay occurred. This current manual documents
unfinished acceptance debt and must not be presented as conformance proof.

## 2026-12-07 Verification Addendum (`goal-a3-a1-5`)

- Re-ran `SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0 /home/yoon/dev/simple/bin/local/simple test test/02_integration/compiler/bootstrap_intensive_spec.spl --mode=interpreter`: `36 total, 0 passed, 36 failed` (explicit tracked in-development failures, 0 fabricated passes). Status transitioned to `fix-implemented-verification-pending` (`wait-verify`) until real compiler/bootstrap owner checks replace the 36 explicit failures.

## 2026-12-18 Verification Addendum (`carb2-L3`, thor linux-aarch64, `03f158655a4`)

- **Verdict: `verification_pending` (NOT closed)** — all 36 acceptance criteria remain explicit tracked `fail(...)` placeholders under `# @tag:in-development`.
- `SEED` (`7822808a`) `test/02_integration/compiler/bootstrap_intensive_spec.spl --mode=interpreter`: `36 total, 0 passed, 36 failed` (`exit 1`). No real compiler/bootstrap owner assertions have replaced `BOOTSTRAP-INTENSIVE-01..36` yet.

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/02_integration/compiler/bootstrap_intensive_spec.spl` (`rc.71`, `SIMPLE_EXECUTION_MODE` unset): `36 failed, 0 passed` (`132.05s`; all 36 `BOOTSTRAP-INTENSIVE-01..36` explicit `fail(...)` placeholders remain active).
