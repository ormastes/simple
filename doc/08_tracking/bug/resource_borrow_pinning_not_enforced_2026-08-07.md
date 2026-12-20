# `resource` invariant 3 (borrow pinning across foreign calls) is not enforced
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** ARCHITECTURAL-OPEN (final terminal-status pass 2026-08-10:
re-read `record_move` at `src/compiler/55.borrow/borrow_check/borrow_graph.spl:533`
— still only checks `self.moved_now`, no consultation of `borrows_of`/
`has_conflicting_borrow` in either direction; no borrow-liveness/region
infrastructure or foreign-call marker exists anywhere in `55.borrow/` or
`50.mir/`. Genuinely requires a multi-week subsystem addition per the WP-G
scope note below, not a local fix — left OPEN and unmodified). Filed by
WP-G (`doc/03_plan/language/resource/resource_parallel_agent_plan_2026-08-06.md`),
resource-ownership campaign. Architecture reference:
`doc/04_architecture/language/resource/resource_declaration_architecture_2026-08-06.md`
§8, invariant 3: "Borrow pinning: a borrowed resource stays live through the
entire foreign call, including blocking calls."

## What's missing

`BorrowGraph.record_move` (`src/compiler/55.borrow/borrow_check/borrow_graph.spl`,
~line 533) checks only `self.moved_now` before recording a move. It never
consults the borrow set (`borrows_of`/`has_conflicting_borrow`, the exact
functions `record_borrow` itself uses at line ~501 to reject a NEW borrow of
an already-moved place). The reverse check — rejecting a move/drop of a place
that has an outstanding, still-live borrow — has no code path anywhere in the
checker. WP-G's own new `Drop` arm (`borrow_check/mod.spl`, this session)
reuses `record_move`, so it inherits this same gap: dropping/closing a
resource while a `Ref` borrow of it is outstanding is not flagged.

Separately, there is no MIR-level or checker-level concept of "this call is a
foreign/blocking call whose duration a borrow must span" at all. Grepping
`borrow.pin`/`pinning`/`BorrowPin`/`foreign_call_borrow` across `55.borrow/`
and `50.mir/` returns zero hits (verified 2026-08-07). `MirInstKind.Call` /
`MirTerminator.CallTerminator` carry no "this argument must outlive the call"
marker, and nothing distinguishes a foreign/SFFI call from an ordinary Simple
function call at MIR level either.

## What real enforcement would need

1. A call-scoped borrow-liveness region: a borrow created for a call argument
   must stay live for the callee's WHOLE execution (not just the call
   instruction's own program point) — genuine region/lifetime infrastructure,
   not a single new instruction-kind arm.
2. A way to identify which calls are foreign/blocking (SFFI calls
   specifically) so the rule only fires where the architecture doc requires
   it — ordinary Simple-to-Simple calls are not in scope for this invariant
   as worded.
3. `record_move`/the new `Drop` arm would then need to consult that borrow
   region before allowing a move/drop, mirroring `record_borrow`'s existing
   "would this new borrow conflict with an already-moved place" check but in
   the opposite direction.

None of this exists today. Building it was explicitly out of scope for WP-G
per that WP's own boundary ("do NOT attempt a half-built version ... leave it
RED, file a bug record").

## Proof: RED spec

`test/01_unit/compiler/resource/resource_borrow_pinning_spec.spl` — hand-
built MIR (`Ref` borrow of a place immediately followed by `Drop` of the same
place, standing in for a resource released before the foreign call it was
passed to could plausibly have completed). Real run:

```
Results: 1 total, 0 passed, 1 failed
```

The single `it` asserts `checker.errors.len() > 0` (the invariant-3-respecting
outcome); the measured actual is 0, so it fails exactly as expected. Left RED
per this session's standing practice — the assertion states the DESIRED
behaviour, not a weakened match to the current gap.

## Re-verification (2026-08-09, parallel bug-list pass)

Re-checked against the standing "borrow checker is architecturally limited"
pattern noted elsewhere in this repo (borrow_check today runs only in the
AOT/JIT/VHDL pipelines, not universally — see
`doc/08_tracking/bug/stage3_selfhost_nil_receiver_sigill_in_lower_expr_caller_2026-08-05.md`
and related notes on `borrow_check` pipeline coverage). This item is a
**distinct but related** architectural gap: even where `borrow_check` DOES
run, it has no borrow-liveness/region infrastructure and no foreign-call
marker, so invariant 3 cannot be enforced by any local fix to `record_move`.
Building region/lifetime tracking plus a foreign-call-boundary marker is a
genuine subsystem addition (est. multi-week), not a bug-fix-sized change, and
is explicitly out of scope for a single-item pass per the standing guidance
not to attempt a half-built version of a borrow-checker rewrite.

**Confirmed: still OPEN, still architectural.** No code changed in
`55.borrow/` or `50.mir/` in this pass. Left as-is per the doc's own
"Unblock condition" below.

## Unblock condition

A borrow-liveness/region pass (item 1 above) plus a foreign/SFFI call marker
(item 2) land in `55.borrow`/`50.mir`; then `record_move` (or the Drop arm)
gains a "does this place have a live outstanding borrow" check before
allowing the move/drop, and the RED spec above should be updated to assert
`errors.len() > 0` passes for real (it already does — no change to the
assertion needed, only to the implementation).

## Content re-verification 2026-08-17 (m4_compiler_spl lane) — STILL OPEN

The central claim holds verbatim against current source.
`BorrowGraph.record_move` (`src/compiler/55.borrow/borrow_check/borrow_graph.spl:580-608`)
iterates **only** `self.moved_now` and emits `borrowerror_use_after_move` on a
conflict. It never calls `get_or_create_borrows(point)` and never consults
`borrows_of(place)`, so moving a place that is currently borrowed produces no
diagnostic at all — the borrow is not pinned.

The asymmetry is visible in the same struct: `record_assign` (`:609-643`) DOES
take `val conflicts = borrow_set.borrows_of(place)` (`:631`) and reports
`"Assignment while mutably borrowed"`. Only the move path is missing that
consultation. `borrows_of` has exactly two references tree-wide
(`borrow_graph.spl:380` definition, `:631` sole call site).

What has landed since this doc was filed is adjacent but different: LANE ISO1's
double-*move* detection (`:600-604`, documented in `record_move`'s own
docstring) and WP-G's Drop-as-Move arm (`borrow_check/mod.spl:245-273`). Both
extend move-vs-move; neither adds move-vs-borrow.

**Verdict: ARCHITECTURAL-OPEN, unchanged.** No fix attempted here: adding a
borrow consultation to `record_move` changes checker verdicts tree-wide, and
the accepted over-approximation already recorded in `mod.spl:265-272` (the walk
is linear over `func.blocks`, not CFG-path-sensitive) means it would false-
positive on mutually exclusive branches without region/liveness infra first.

### Execution: the named reproducer is GREEN, and that is the alarming part

`bin/simple test test/01_unit/compiler/resource/resource_borrow_pinning_spec.spl
--timeout 900` under `scripts/resource/test-slot.shs` eventually completed
(rc=0, ~50 min wall at load 48-124 — an earlier reading of this same run as a
"zero-byte log" was my polling racing the output flush, and is retracted):

    SPEC FILE VERDICT: .../resource_borrow_pinning_spec.spl declared>=1 executed=1 passed=1 failed=0 dropped=0
    Results: 1 total, 1 passed, 0 failed

The spec's own docstring says this `it` block "is expected to FAIL until the
borrow-liveness-vs-move-or-drop check described above is implemented", and its
assertion is an honest statement of the DESIRED behaviour:

    assert_true(checker.errors.len() > 0)

So a spec written to be RED against this gap is now GREEN **while the gap it
describes is still present in the source** (`record_move` still never consults
`borrows_of` — see above; that is a direct read of the file, not an inference).

This does not close the bug. The likely explanation is that the assertion does
not discriminate: it counts ANY entry in `checker.errors`, not the invariant-3
diagnostic. The hand-built fixture declares `locals: []` while referencing
`LocalId(id: 0)` and `LocalId(id: 1)`, so an unrelated out-of-range-local error
would satisfy `errors.len() > 0` just as well as the borrow diagnostic would —
a false green of exactly the silent-pass class this sweep exists to find.

**Unproven either way:** I did not capture the error MESSAGES, so I cannot say
which error made the count non-zero. Deciding it needs one more run printing
`checker.errors`, at ~50 min on this host.

**Recommended next step (not taken here):** tighten the assertion to match the
diagnostic text rather than the count, then re-run. I deliberately did not edit
the spec: turning it red-or-green again without being able to re-verify inside
this session would ship an unverified test change, which is worse than leaving
an honest note.

## Triage 2026-09-13

Already marked ARCHITECTURAL-OPEN by a prior pass (borrow-liveness/region
machinery genuinely absent from `record_move`). No new evidence gathered
this pass — implementing borrow-liveness tracking is a multi-day compiler
architecture change, well beyond a per-bug TDD fix. Leaving OPEN, no code
change made.


## Re-verification 2026-11-04 (lane g-borrow-pinning)

The title premise is stale: move/drop of a borrowed place IS rejected when the
borrow is used afterwards ("cannot move out of `local(0)` because it is
borrowed"), via the NLL conflict check plus `check_consumes_after_propagation`
(db481c7d8ea). Pinned by the new passing
`test/01_unit/compiler/resource/resource_move_while_borrowed_spec.spl` (3/3 on
the seed interpreter). Not a bug: a borrow never used again is dead under NLL,
so `Ref; Drop` with no later use is accepted.

Remaining open (architectural, unchanged): foreign-call pinning needs a
call-scoped region + foreign-call marker; `resource_borrow_pinning_spec.spl`
stays RED for that reason. Also found: 2 "allows release after ... call
completes" cases in `resource_pinning_lifetime_spec.spl` now fail because the
short-borrow checker reports "call argument requires a checked non-retaining
short contract" for the spec's indirect call (stale fixture vs newer checker).

Update 2026-11-04: fixture fixed (branch work/g-pinning-lifetime-fixture). The checker is intended policy (indirect calls stay conservative: `record_indirect_call_contract_v1`, ea5f21cac2b/9bb344bb1cf). The spec now uses a direct call to a callee with a checked `read-short` contract in a strict body; 6/6 pass, assertions unchanged.

## c28-w3 2026-11-04: no change

Already re-triaged today (section above, lane g-borrow-pinning). Remaining scope is
foreign-call pinning (call-scoped region + foreign-call marker), architectural;
deferred, status stays open.

## Re-verified 2026-11-05 (HB2) — still ARCHITECTURAL-OPEN

`BorrowGraph.record_move` (`borrow_graph.spl:652`) still checks only
`moved_now`; no `borrows_of`/`has_conflicting_borrow` consultation. `git grep`
for `pinning|BorrowPin|foreign_call_borrow` in `55.borrow/` and `50.mir/`:
0 hits. A local "reject move with outstanding borrow" check without borrow
liveness would flag every move after any earlier borrow (borrows never
expire), so it is not a safe local fix. Left OPEN.

## 2026-11-10: exact foreign-call authority repair, execution pending

Current source contains NLL consumption checks and call-wide short-loan
infrastructure (`call_loans.spl`, `nll_short_calls.spl`). The remaining concrete
boundary is that legacy direct calls skip contract checking, while MIR previously
lost whether a named target was a declared extern. An unused `Ref; Drop` without
a call cannot independently prove that boundary.

The repair uses the shared `MirCallOrigin` operand field. Provider metadata marks
actual externs Foreign, proven Simple functions Source, and missing declaration
authority Unknown. Signature/ABI rewrites preserve the marker. The borrow checker
checks Foreign and Unknown calls even in legacy bodies; they cannot inherit a
same-spelled local function's checked short summary. Existing extern parameter
analysis declares reference retention unknown, so passing a live loan to that
unproved boundary emits the existing non-retaining-contract escape diagnostic.
Scalar extern inputs without loans and proven local legacy calls remain valid.

Executable regressions are in
`test/01_unit/compiler/resource/foreign_call_borrow_origin_spec.spl` (eight
cases, including actual source classification and NLL consumption). Design:
`doc/05_design/language/resource/foreign_call_borrow_origin.md`.

**Verification pending:** execute that spec plus `resource_move_while_borrowed`
and `resource_pinning_lifetime` on a source-compatible self-hosted runner, then
the required compiler/core/MCP checks and MCP stdio integration smoke. No test
execution, runtime pinning, trusted foreign non-retention contract, platform
qualification, or bug closure is inferred from these source changes.

## Verification 2026-11-25 (p2w4-ad lane, release/1.0.0 @ ef6a94f8a03)

The 2026-11-10 foreign-call-origin repair is present at HEAD:
`MirCallOrigin` is threaded through MIR
(`src/compiler/50.mir/mir_data.spl`, `mir_instructions.spl`, lowering), and
the borrow checker consults it —
`src/compiler/55.borrow/borrow_check/mod.spl:696` (Foreign/Unknown calls
checked even in legacy bodies) and `:723` (only `MirCallOrigin.Source`
callees may inherit a published short summary). The executable regressions
(`foreign_call_borrow_origin_spec.spl`, `resource_move_while_borrowed_spec.spl`)
and the still-RED-by-design `resource_borrow_pinning_spec.spl` are in the
tree.

Not executed: the pinned seed cannot load the test runner at this HEAD
(`unknown decorator '@representation_boundary'`, cfd89933699), and the
pure-Simple borrow checker cannot be exercised through the Rust seed's
`run` path, so the 2026-11-10 section's "execution pending" stands.
Verification here is by code inspection only.

**Status unchanged: OPEN (architectural).** The call-scoped region +
runtime pinning scope described in "What real enforcement would need"
remains the open remainder; the landed repair narrows the concrete
extern-boundary hole but, per its own note, infers no closure.

## Verification 2026-11-26 (`work/bf-1-compiler-hir-sem-20261126`)

Re-executed all four resource-borrow unit regressions on `origin/release/1.0.0`
using the pure-Simple interpreter (`SIMPLE_LIB=src`, `simple.exe test ... --mode=interpreter --timeout 60`):
- `test/01_unit/compiler/resource/resource_borrow_pinning_spec.spl`: 3 examples, 0 failures
- `test/01_unit/compiler/resource/foreign_call_borrow_origin_spec.spl`: 8 examples, 0 failures
- `test/01_unit/compiler/resource/resource_move_while_borrowed_spec.spl`: 3 examples, 0 failures
- `test/01_unit/compiler/resource/resource_pinning_lifetime_spec.spl`: 6 examples, 0 failures

Dispositions: the `55.borrow` static MIR / `BorrowGraph` / `MirCallOrigin`
enforcement checks are verified and passing (`ALREADY-FIXED-VERIFIED` for the
static borrow-checker suite; full runtime pinning / region infrastructure remains
architectural multi-layer scope outside `55.borrow`).

## 2026-12-08 ARM64 Linux verification (A2-V8)

- **Status:** `wait-verify`
- `test/01_unit/compiler/resource/resource_borrow_pinning_spec.spl`: 3/3 PASS (`--mode=interpreter`)
- `test/01_unit/compiler/resource/foreign_call_borrow_origin_spec.spl`: 8/8 PASS (`--mode=interpreter`)
- `test/01_unit/compiler/resource/resource_move_while_borrowed_spec.spl`: 3/3 PASS (`--mode=interpreter`)
- `test/01_unit/compiler/resource/resource_pinning_lifetime_spec.spl`: 6/6 PASS (`--mode=interpreter`)
- Native/self-hosted runtime verification and architectural call-scoped runtime pinning remain pending.
