# Observer identity, completeness and bounded emission

**Status:** AUTHORED_UNRUN. **Document kind:** AUTHORED_MANUAL, not generated output.

**Requirements:** REQ-04, REQ-11, REQ-13. **Authored scenarios:** 9; declarations are not executed-case evidence.

**Source:** [observation_spec.spl](../../../../../test/03_system/compiler/jit_loader_acceptance/observation_spec.spl).

**Source SHA-256:** `4cffc4ecc950fca9ac4c0d1614a770ae53f4e26b7fe058222c2eb2d16b6132ad`.

These workflows describe production codec/fold/Spy behavior and the hosted emitter/drain. No actual profile, native hook trace or target result is supplied. Canonical docgen is BLOCKED: one RC71 smoke requested 180 seconds, loaded a 2,110-file closure and reached parsing 10 before supervisor termination; observed wall including termination was 196.295 seconds. It produced no manual; stub status is UNKNOWN. The [retained diagnostic receipt](../../../../../doc/09_report/compiler/evidence/jit_loader_acceptance_docgen_2026-12-02.sdn) records that failed generation attempt. Larger local logs remain under the ignored `build/jit-loader-evidence/manual-docgen-smoke-20261202/` directory.

## Prerequisites

The missing-trace CLI and fresh pre-initialization process scenarios require `SIMPLE_ACCEPTANCE_CLI` to name a separately admitted local CLI executable, distinct from the running native SSpec image. The caller qualifies the CLI and test producer/runtime with exact source/binary/provider identities; the helper does not admit provenance. Selecting the current test image deliberately returns an error, preventing accidental AOT self-launch. Windows execution also requires the current native environment-snapshot and captured-child provider, including `process_run_bounded_environment_v1`.

The in-process codec/fold/emitter scenarios do not acquire this CLI selector unless they call the shared process helper. Missing process prerequisites must fail and return; they cannot satisfy a missing-file or pre-initialization oracle.

## Scenarios

### should report exact module generation and function identities with raw clock units

1. Encode three completed calls whose numeric function ID is reused.
   - Expected: six 96-byte records, total `576` bytes.
2. Read the wire stream through the same production report used by Spy.
   - Expected clock line: `clock: unknown (raw ticks; no nanosecond conversion)`; domain is empty and ticks-per-second is `0`.
   - Expected separate report rows: `11  1  7  1  1  10  10  1  0`, `22  1  7  1  1  20  20  1  0`, and `11  2  7  1  1  30  30  1  0`; final status is complete. Reused function ID `7` must not merge module/generation identities.

### should retain loss sequence gaps and invalid identity as incomplete evidence

1. Record an interrupted call, a control-sequence gap and an invalid raw edge.
2. Keep only the later complete call's duration and disclose every damaged region.
   - Expected: lost events `3`, open entries `1`, unmatched exits `2`, invalid edges `1`, and positive discontinuity count. The checked function has entries `2`, completed calls `1` and inclusive ticks `10`; final status begins `status: incomplete`.

### should reject a missing trace through the real Spy command without printing a profile

1. Choose an absent trace path without creating or replacing a file.
2. Run the actual Spy CLI and retain its failure status and diagnostic.
   - Expected: status `1`, `spy-error: trace file not found: <chosen path>`, no `spy profile:` text and no unrelated `observer-preinit accepted=` output.

### should consume successive chunks while keeping bounded function and context state

1. Start a bounded capture and observe an outer call entering its child.
   - Expected: two pending open entries.
2. Append their exits and report elapsed ticks without retaining event history.
   - Expected: four events, two function rows, one context, empty stack, zero open entries/drops; outer call has inclusive `40`, exclusive `30`, one completed call and zero incomplete calls. Completeness is true.

### should disclose function context and depth capacity refusals while preserving valid work

1. Accept one complete call at the configured resource limits.
2. Submit a second function, another context and an excessive recursive depth.
   - Expected: capacity drops `3`, one function/context retained, empty remaining stack, open entries `1`, unmatched exits `1`; retained completed call has count `1` and inclusive ticks `10`. Completeness is false.

### should disclose rejected records and a truncated tail instead of pairing across corruption

1. Place a malformed wire record between a call's entry and exit.
2. Read the damaged recording through the production decoder and report.
   - Expected: rejected records `1`, trailing bytes `3`, open entries `1`, unmatched exits `1`, discontinuities `2`; checked row has zero completed calls and zero inclusive ticks. Final status is incomplete, so no precise duration crosses corruption.

### should drain a bounded emitter call into the shared observer fold

1. Explicitly initialize the production ring and record one call.
   - Expected: entry at tick `10` and exit at `30` both accepted; buffered count `2`.
2. Drain through the production adapter and read the exact completed call.
   - Expected: one entry, one call, duration `20` ticks and complete profile; ring count returns to zero, lost total is zero, emitter completeness is true.

### should retain a full ring prefix and disclose the dropped event at drain end

1. Fill the initialized fixed-capacity ring with known function IDs.
   - Expected capacity: `256`.
2. Attempt one additional event and preserve the buffered prefix.
   - Expected: rejection, `256` retained records and lost total `1`; drained records begin with ID `1`, record 255 has ID `256`, and trailing record 256 is Loss with payload `1` and sequence `257`. The drained ring is empty and incomplete.

### should refuse uninitialized and unsupported emitter input without implicit setup

1. Start a fresh process that calls the production emitter before initialization.
   - Expected: status `0` and literal `observer-preinit accepted=false buffered=0 lost=1 complete=false`.
2. Initialize the current ring and reject a kind reserved for no production edge.
   - Expected: kind `999` rejected, zero buffered events, zero lost total and completeness true after explicit initialization.

<details>
<summary>Evidence construction, helper ownership and limits</summary>

Explicit event timelines and the fixed ring contract provide count/duration oracles. V1 encoding feeds the actual production decoder, Spy report and V2 streaming fold; malformed wire bytes are intentionally injected. Missing-file and pre-initialization paths use the [shared child-process helper](../../../../../test/helpers/jit_loader_acceptance_v1.spl), preserving crash statuses and explicit infrastructure failures.

For those child paths, the helper rejects source files and linked leaf/ancestor paths, resolves final executable identity, and refuses the current test image. The existing strict fixture receives the explicit CLI override and pins child `SIMPLE_BINARY`/`SIMPLE_BIN` accordingly. These checks establish path/identity constraints, not an admitted native issuer or artifact. The helper's separate SDN-reader path does not require the CLI selector.

Synthetic wire events do not prove native instrumentation delivery. Hosted ring/drain behavior does not prove target no-allocation or interrupt safety; the host drain allocates by design. No counter overhead, p95/RSS budget, CPU/OS qualification, deterministic replay or real target scheduler evidence is established here.

</details>
