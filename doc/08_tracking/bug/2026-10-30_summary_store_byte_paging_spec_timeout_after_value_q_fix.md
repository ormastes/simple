# summary_store_byte_paging_spec times out (>900s) once `value?` parses

- Status: OPEN 2026-10-30
- Component: interpreter/seed runtime performance, or spec sizing
- Spec: `test/01_unit/compiler/cache/summary_store_byte_paging_spec.spl`
- Found by: verification of PR #5478 (seed parser: trailing `?` glued onto member names)

## Symptom

Before #5478 the spec failed fast: 0/3, each example with
`class SummaryLookupV1 has no field named value?`. After #5478 that parse error
is gone, and the run is killed at 900s. The output ends with
`Results: 0 total, 0 passed, 0 failed` and no example verdicts.

Measured with a debug seed built from release/1.0.0 plus #5478 (macOS,
`src/compiler_rust/target/debug/simple test <spec>`).

## Likely cause (unconfirmed)

The first example walks the rendered summary once for each `limit` in
`[1, 3, 65, 65536]`. Each step makes a `facade.read` and a `facade.page`
call, runs 10 expectations, and computes about 10 `sha256_text` hashes:
`paging_auth()` twice at 4 each, `paging_token` once, and the page digest once.
With `limit = 1` that is a full round trip per byte. The parse error used to hide this cost.
It has not been profiled. It could be ordinary interpreter slowness, or
superlinear work in `read`/`page`, such as re-rendering the summary or
re-slicing the whole text on every call.

## Next steps

1. Time a single `read`/`page` call against summary size to tell linear from
   superlinear cost.
2. If the per-call cost is superlinear, fix the summary store. If it is linear
   and only the interpreter is slow, record the cost and run the
   spec on the native/compiled lane. Do not weaken the byte-boundary coverage.

Related, separate defect: `summary_store_v1_spec` example 1 still fails after
#5478 with `method to_bytes not found on type str`.

## Measurement 2026-12-11 (release/1.0.0 @ ba39f22f819, Linux x86-64, seed built from this commit)

Per-call scaling probe (same store/facade setup as the spec, rendered = 314 bytes):
- `facade.read(..., limit=1)` x20: ~750 ms/call
- `facade.read(..., limit=65536)` x20: ~719 ms/call

Per-call cost is CONSTANT in limit/size -> LINEAR per call, exactly the doc's
"ordinary interpreter slowness" branch (dominated by sha256_text: the spec
re-derived `paging_auth()`'s four digests inside every loop iteration, plus the
token/page-digest hashes the assertions require). Estimated spec total with
limit=1 loops: ~314 x 2 loops x ~0.75-1 s plus the other limits -> >900 s.

Repair landed (spec-side, coverage unchanged): hoisted the loop-invariant
`paging_auth()` to one `val auth` per example in the byte-paging example (both
the read loop and the page loop). Assertions, limits, and byte-boundary coverage
are identical. Post-repair timing is recorded on the PR; the residual cost is
interpreted sha256 and per the doc's next steps this spec's full-speed lane is
native/compiled (native re-measure remains owed to the runtime lane).

Related defect `summary_store_v1_spec` example 1 `method to_bytes not found on
type str` was NOT re-examined here (tracked separately per the doc).

Post-repair run 2026-12-11: `simple test
test/01_unit/compiler/cache/summary_store_byte_paging_spec.spl` -> 3/3 PASS
(outcome=OK), ELAPSED=646 s while sharing the host with one other spec run
(solo estimate ~350-450 s). Previously killed at 900 s with 0 examples
reported. Still interpreter-sha256-bound; native-lane re-measure remains owed.

## 2026-12-13 continuation oracle follow-up

The prior change hoisted the facade's authentication fixture out of the
main loops. The independent token oracle still built that fixture for
every incomplete page. Each example now constructs the four immutable
digests once, then passes the same auth value to summary projection,
facade operations and expected-token construction. The oracle still
computes its own token hash for every cursor. Limits, page boundaries and
assertions are unchanged.

A Linux interpreter library probe extracted the spec's helper functions.
For cursor 9 and path `pkg/é한😀.spl`, all five limits (1, 3, 65, 65536
and max i64) matched independent SHA-256 calculations before and after.
The one-shot runs including imports took 5.429 s and 5.130 s respectively.
That sample removes 20 redundant auth digests across five continuations
and does not establish full-suite timing. A separate facade sample with
a 161-byte limit hit a 60 s timeout before a verdict. The prior passing
full run was not repeated. Native timing remains open.
