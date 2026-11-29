# spy_spec

> Spy Test Double Specification

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# spy_spec

Spy Test Double Specification

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/common/testing/mock/spy_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

Spy Test Double Specification

A `Spy` is the recording half of a mock: code under test calls
`record_call(method, args)` on it instead of reaching a real collaborator,
and the spec then asks what happened. Each call becomes one `CallRecord`
whose argument list starts with the method name, followed by the call's own
arguments, and whose `call_number` is its zero-based position in the log.

Queries match on that leading method slot:

- `method_called(m)` answers whether `m` was called at least once;
- `method_call_count(m)` and `get_calls(m)` count and return only the calls
  to `m`, in call order;
- `total_calls()` counts every call recorded through `record_call`;
- `summary()` renders a human-readable log, one indented line per call.

A record with an empty argument list names no method and never matches any
query. The only way to get one is to build the `calls` list by hand, which
is also why `total_calls()` (a counter kept by `record_call`) can differ
from `calls.len()` for a hand-built spy.

There is one implementation, in `std.common.testing.mock.spy`; the
`nogc_sync_mut`, `nogc_async_mut` and `gc_async_mut` trees re-export it and
`gc_sync_mut` keeps a compatibility facade. The last scenario loads `Spy`
through every one of those paths and checks they are the same class.

Run: `bin/simple test test/01_unit/lib/common/testing/mock/spy_spec.spl`.

## Scenarios

### Spy test double

#### starts empty: no calls, nothing matched

- a fresh spy has recorded nothing
   - Expected: spy.total_calls() equals `0`
   - Expected: spy.calls.len() equals `0`
   - Expected: spy.method_called("save") is false
   - Expected: spy.method_call_count("save") equals `0`
   - Expected: spy.get_calls("save").len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("a fresh spy has recorded nothing")
val spy = Spy.new("store")
expect(spy.total_calls()).to_equal(0)
expect(spy.calls.len()).to_equal(0)
expect(spy.method_called("save")).to_equal(false)
expect(spy.method_call_count("save")).to_equal(0)
expect(spy.get_calls("save").len()).to_equal(0)
```

</details>

#### records the method name first, then the call's arguments, numbered in order

- two calls are recorded with their arguments
   - Expected: spy.total_calls() equals `2`
   - Expected: spy.calls[0].args equals `["save", "k1", "v1"]`
   - Expected: spy.calls[0].call_number equals `0`
- the second call carries the next call number
   - Expected: spy.calls[1].args equals `["load", "k1"]`
   - Expected: spy.calls[1].call_number equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("two calls are recorded with their arguments")
var spy = Spy.new("store")
spy.record_call("save", ["k1", "v1"])
spy.record_call("load", ["k1"])
expect(spy.total_calls()).to_equal(2)
expect(spy.calls[0].args).to_equal(["save", "k1", "v1"])
expect(spy.calls[0].call_number).to_equal(0)
step("the second call carries the next call number")
expect(spy.calls[1].args).to_equal(["load", "k1"])
expect(spy.calls[1].call_number).to_equal(1)
```

</details>

#### records a call with no arguments as just the method name

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
var spy = Spy.new("clock")
spy.record_call("tick", [])
expect(spy.calls[0].args).to_equal(["tick"])
expect(spy.method_called("tick")).to_equal(true)
```

</details>

#### counts and returns only the calls to the asked method, in call order

- interleave calls to two methods
- save was called twice, load once, delete never
   - Expected: spy.method_call_count("save") equals `2`
   - Expected: spy.method_call_count("load") equals `1`
   - Expected: spy.method_call_count("delete") equals `0`
   - Expected: saves.len() equals `2`
   - Expected: saves[0].args equals `["save", "a"]`
   - Expected: saves[1].call_number equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("interleave calls to two methods")
var spy = Spy.new("store")
spy.record_call("save", ["a"])
spy.record_call("load", ["a"])
spy.record_call("save", ["b"])
step("save was called twice, load once, delete never")
# oracle: counts follow directly from the three record_call lines above
expect(spy.method_call_count("save")).to_equal(2)
expect(spy.method_call_count("load")).to_equal(1)
expect(spy.method_call_count("delete")).to_equal(0)
val saves = spy.get_calls("save")
expect(saves.len()).to_equal(2)
expect(saves[0].args).to_equal(["save", "a"])
expect(saves[1].call_number).to_equal(2)
```

</details>

#### answers method_called for a called and an uncalled method

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
var spy = Spy.new("store")
spy.record_call("load", ["a"])
spy.record_call("save", ["a"])
expect(spy.method_called("save")).to_equal(true)
expect(spy.method_called("delete")).to_equal(false)
```

</details>

#### never matches a hand-built record that has no method slot

- a spy built directly with an empty-args record
   - Expected: spy.method_called("") is false
   - Expected: spy.method_call_count("") equals `0`
   - Expected: spy.get_calls("").len() equals `0`
- total_calls counts record_call calls, not the hand-built list
   - Expected: spy.total_calls() equals `0`
   - Expected: spy.calls.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("a spy built directly with an empty-args record")
val empty = CallRecord(args: [], timestamp: 0, call_number: 0)
val spy = Spy(name: "manual", calls: [empty], call_count_value: 0)
expect(spy.method_called("")).to_equal(false)
expect(spy.method_call_count("")).to_equal(0)
expect(spy.get_calls("").len()).to_equal(0)
step("total_calls counts record_call calls, not the hand-built list")
expect(spy.total_calls()).to_equal(0)
expect(spy.calls.len()).to_equal(1)
```

</details>

#### summarises the spy name, the call count, and one line per call

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
var spy = Spy.new("store")
spy.record_call("save", ["k"])
spy.record_call("load", [])
val text_out = spy.summary()
expect(text_out).to_start_with("Spy 'store': 2 call(s)\n")
expect(text_out).to_contain("save")
expect(text_out).to_contain("load")
expect(text_out.split("\n").len()).to_equal(4)
```

</details>

#### summarises an empty spy as the header line alone

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
expect(Spy.new("idle").summary()).to_equal("Spy 'idle': 0 call(s)\n")
```

</details>

#### is one class behind every family import path

- a spy made through each family path behaves identically
   - Expected: sync_spy.method_call_count("m") equals `1`
   - Expected: async_spy.method_call_count("m") equals `1`
   - Expected: gc_async_spy.method_call_count("m") equals `1`
   - Expected: gc_sync_spy.method_call_count("m") equals `1`
- and every family-path spy is accepted where the common Spy is expected
   - Expected: as_common.len() equals `4`
   - Expected: common_spy_total(sync_spy) equals `1`
   - Expected: common_spy_total(async_spy) equals `1`
   - Expected: common_spy_total(gc_async_spy) equals `1`
   - Expected: common_spy_total(gc_sync_spy) equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("a spy made through each family path behaves identically")
var sync_spy = SyncSpy.new("s")
var async_spy = AsyncSpy.new("a")
var gc_async_spy = GcAsyncSpy.new("g")
var gc_sync_spy = GcSyncSpy.new("gs")
sync_spy.record_call("m", ["1"])
async_spy.record_call("m", ["1"])
gc_async_spy.record_call("m", ["1"])
gc_sync_spy.record_call("m", ["1"])
expect(sync_spy.method_call_count("m")).to_equal(1)
expect(async_spy.method_call_count("m")).to_equal(1)
expect(gc_async_spy.method_call_count("m")).to_equal(1)
expect(gc_sync_spy.method_call_count("m")).to_equal(1)
step("and every family-path spy is accepted where the common Spy is expected")
val as_common: [Spy] = [sync_spy, async_spy, gc_async_spy, gc_sync_spy]
# oracle: each family import re-exports the one common class, so all four
# fit a [Spy] and a Spy parameter, and each recorded exactly one call
expect(as_common.len()).to_equal(4)
expect(common_spy_total(sync_spy)).to_equal(1)
expect(common_spy_total(async_spy)).to_equal(1)
expect(common_spy_total(gc_async_spy)).to_equal(1)
expect(common_spy_total(gc_sync_spy)).to_equal(1)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-LIB`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `5962a32a28e2ec5f5cc7ba1fe9e15b8752c74ad4dcd8792dcb3ca8d999d765e3`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `5962a32a28e2ec5f5cc7ba1fe9e15b8752c74ad4dcd8792dcb3ca8d999d765e3`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `5962a32a28e2ec5f5cc7ba1fe9e15b8752c74ad4dcd8792dcb3ca8d999d765e3`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **80/100**; effective score: **80/100**; blockers: **0**.

SSpec documentization score: 80/100
source: 01_unit/lib/common/testing/mock/spy_spec.spl
mirror: doc/06_spec/01_unit/lib/common/testing/mock/spy_spec.md (current)
findings: 10 blockers: 0
  narrative=100 structure=60 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/common/testing/mock/spy_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 26 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/common/testing/mock/spy_spec.spl:54:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'starts empty: no calls, nothing matched' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/testing/mock/spy_spec.spl:64:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'records the method name first, then the call's arguments, numbered in order' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/testing/mock/spy_spec.spl:77:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'records a call with no arguments as just the method name' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/testing/mock/spy_spec.spl:88:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'counts and returns only the calls to the asked method, in call order' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/testing/mock/spy_spec.spl:105:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'answers method_called for a called and an uncalled method' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/testing/mock/spy_spec.spl:129:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'summarises the spy name, the call count, and one line per call' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/testing/mock/spy_spec.spl:140:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'summarises an empty spy as the header line alone' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/lib/common/testing/mock/spy_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/common/testing/mock/spy_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
