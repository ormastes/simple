# Concurrent documentation contract drift

- **Status:** FIXED (P2)

Observed on the frozen `release/1.0.0` source `edb548cd1500a2df847aafbea1ffa4b8c1c10e74` with the explicitly selected Windows P1 diagnostic producer, `simple-local-20261130-lazy5.exe`.

The whole source-doctest campaign reports three actor examples blocked by private `actor_spawn`, plus three concurrent-module failures. The mutex example treats an optional lock result as its stored integer; the collection example imports a private constructor, mixes value types and calls the absent `has` method.

The actor examples are obsolete rather than evidence of a working legacy actor API. `src/lib/nogc_sync_mut/concurrent/actor_hooks.spl` deliberately rejects every legacy operation with `E-SFFI-ACTOR-LEGACY-ABI`: the old erased handler/message ABI was unsafe. Preserve that fail-closed boundary and private constructor. Do not make its old workflow public merely to turn examples green.

The replacement documentation identifies four obsolete working-actor samples as retired, not executed or passing. A real public-consumer regression must assert the exact visibility refusal for that legacy constructor. The two affected live examples should instead use `Mutex.with_lock` and an owner-local, consistently typed `HashMap` with `contains_key`. Existing two passing examples remain retained evidence.

Original evidence: `build/verify/windows-whole-tests-20261130/campaign-local-p1/stdout.log`. Focused validation and producer identity will be recorded alongside this bug after execution. MC/DC and native runtime qualification are not established by P1 interpreter evidence.

## Focused validation

`concurrent_doc_contracts_spec.spl` executed the two modified live examples successfully. Its initial third case exposed a test-harness string interpolation mistake, not an actor runtime failure. Literal braces were corrected, and only that selected scenario was rerun from an artifact inside the fixes checkout with `SIMPLE_PROJECT_ROOT` explicitly bound. It passed with the exact private `actor_spawn` and not-visible refusal markers. The two positive examples were not repeated.

The accepted receipts therefore cover three executed, passing scenarios across two invocations. Four historical actor workflows are retired and not run. The original two unmodified passing concurrent-module examples retain their prior evidence. An earlier negative-only pass whose artifact location selected the original checkout is diagnostic only. See `build/verify/windows-whole-tests-20261130/concurrent-doc-contracts/validation.sdn` for this partition.

Producer: Windows P1 `simple-local-20261130-lazy5.exe`, SHA-256 `6a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b`, canonical Simple runner, interpreter mode, no Rust runner override. This is functional diagnostic evidence with unavailable MC/DC, not native concurrency qualification.

## Verification 2026-12-07 (ARM64 Linux, goal-a2-a2-6)

- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/lib/concurrent/concurrent_doc_contracts_spec.spl`: 3/3 PASS
  - `test/01_unit/lib/concurrent/concurrent_actor_retirement_contract_spec.spl`: 3/3 PASS
