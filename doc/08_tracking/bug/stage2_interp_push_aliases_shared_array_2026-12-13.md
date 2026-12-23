# Stage 2 interpreter: `push` mutates an array shared with another binding

**Filed:** 2026-12-13 (lane sub4-s2-rss, Fable review of `work/sub4-s2-rss-20261213`)
**Status:** verification_pending (reopened 2026-12-19, synced with bug shard; `blk_c21fb_push` pending `interpreter_backend_walker_slice1_spec.spl` on Stage 2; prior fix 2026-12-14 on work/sub4-s2-push-own-20261213)
**Area:** self-hosted backend interpreter (`src/compiler/70.backend/backend/interpreter_control.spl`, `push`/`append` arm)

On Stage 2 the interpreter keeps a binding's array as a native `[Value]` handle,
and `var c = b` stores the same handle. `push`/`append` grows that handle in
place and writes it back, so every alias grows too. The seed keeps value
semantics.

Reproducer:

```
fn main() -> i64:
    var b = [1, 2, 3]
    var c = b
    c.push(5)
    print "b={b} c={c}"
    0
```

Outputs (2026-12-13; Stage 2 run under `systemd-run --user --scope -p MemoryMax=10G`):

```
seed bin/local/simple:      b=[1, 2, 3] c=[1, 2, 3, 5]
Stage 2 83e5326c1d9ba6ca:   b=[1, 2, 3, 5] c=[1, 2, 3, 5]
```

This predates the lane: old Stage 2 `23f794da` behaves the same. An index store
does not alias, because it copies once and then writes in place only while
`Environment.owns_array` holds. A fix can give `push` the same treatment.

See `stage2_interp_copyout_spec_segv_over_8g_2026-12-13.md`.

## Implementation follow-up

The ordinary result-producing path now detaches before growing the array.
Discarded local pushes with simple arguments reuse storage only while the
environment still records exclusive ownership after argument evaluation.
The integer update loop detaches its destination once before iteration.

A direct Cranelift probe with a reduced Value enum reproduced the legacy
handle mutation and passed shared, owned, re-shared and loop-copy checks
using the production helpers. Four walker cases cover these alias lifetimes.
The rebuilt Stage 2 reproducer and memory measurements remain outstanding.

## Perf cost of call ownership transfer (todo 1507)

Probe `e1_perf.spl` (n=30000 mut-param fill, `add(xs, i)` + `xs.push(i)`),
each Stage 2 run under `systemd-run --user --scope -p MemoryMax=10G`, with the
run order alternated:

| Stage 2 | e1 wall | e1 peak RSS |
|---|---|---|
| 648069e (before the lane) | 7.5-7.9 s | 1.79-1.83 GB |
| 3cf88146 (f2686b8) | 8.4-8.8 s | 1.83 GB |
| b10f9a6b (322186932cd), on a busier host | 10.0-11.4 s | 1.90 GB |
| 648069e, same runs as above | 8.8-9.3 s | 1.83 GB |
| 3e1d8c8e (a5806bd06e5, on release) | 9.7-10.1 s | 2.02 GB |
| 648069e, same runs as above | 7.6-7.9 s | 1.84 GB |
| fce6db89 (cd6031095fc on release 55e2ccfba10, perf cuts) | 8.96-9.37 s | 1.93 GB |
| 648069e, same runs as above | 7.43-7.70 s | 1.84 GB |

The transfer bookkeeping added 12-34% wall and up to 10% peak RSS to e1 before
the perf cuts (call-site re-read gating, owned-scan scope bound, no copy-out
flag lists); after them it is +21% wall and +5% peak RSS.
Todo 1507 tracks the work to
recover it. Raw logs: `~/.claude/handover/sub4-20261213/s2new_3221869/`, `s2new_a5806bd/` and `s2new_cd60310/`.

## Call-path cost after the pay-for-use cuts (2026-12-15)

The ownership bookkeeping first cost every call, not only calls that move an
array. Seed A/B stubbing (3000 calls, release-only `a38e299` vs the lane)
located it as follows. Full table:
`~/.claude/handover/sub4-20261213/hotspot_seed_20261215.txt`.

| step (stubbed on the seed) | C `mut i64` | D `mut [i64]` | F `[i64]` arg | G scalar arg |
|---|---|---|---|---|
| lane before the cuts vs release | +31% | +33% | +23% | +24% |
| call-site plan + publish | -0.85 s | -0.85 s | -0.15 s | -0.18 s |
| callee slot take + argument scan | -0.9 s | -0.9 s | -0.27 s | -0.23 s |
| bind-loop eligibility checks | -0.4 s | -0.35 s | -0.3 s | -0.2 s |
| statement lent take/clear | -0.25 s | -0.2 s | -0.2 s | -0.12 s |

Cuts: the transfer plan allocates only when it picks a position; the call
site publishes its slots only when the callee can use them (a transferred
array, two array arguments, or one array beside an argument that runs code);
the callee prologue sits behind one check; only callees that may write a
parameter take the transfer (a cached, conservative HIR walk); and the
statement, tail-push and copy-out checks read a field before calling.

Stage 2 57354682 (f2ea92ec181 on release 3c5bfd168a9) against a release-only
Stage 2 at the same base (1a85c221), 60k calls, two alternated runs:

| probe | B | C | D | F | K | G |
|---|---|---|---|---|---|---|
| time vs control | +4.8-5.0% | +4.6-5.7% | +4.9-7.1% | +4.5-5.5% | +3.6-5.7% | +5.2-6.8% |
| RSS per call, warm 10k to 80k (lane / control) | 41.1 / 40.0 KB | 42.1 / 41.1 | 40.2 / 40.0 | 39.8 / 39.5 | 40.0 / 39.6 | 24.8 / 23.8 |

e1 runs 8.87 s at 1.91 GB; the control runs out of memory at 10 GB.

## Write-verdict identity (Fable review of 73b98a70ecd)

The "callee writes this param" verdict (`interp_param_writes`) was cached under
the function's span offset. Two same-named functions at the same offset in two
modules shared a verdict, so a writer could inherit "not written". The caller
then re-owned an array the callee had aliased. Probe
`~/.claude/handover/sub4-20261213/final_review_73b98a7/col/` printed
`kp=[9, 2, 3]` (control: `kp=[1, 2]`).

The verdict is now cached under the defining module (path) and symbol id. Every
hit re-checks the module path, name and span. A verdict is computed only when
the evaluating context's own module table holds exactly that function. Any
other call counts every param as written, which is sound: the transfer is then
taken as before.

Pinned by
`test/01_unit/compiler/backend/interpreter_param_writes_module_identity_stage2_direct_spec.spl`.
On Stage 2 57354682 (before the fix) it fails with
`got kp=[9, 2, 3] a=[9, 2, 3]`.

## Err-exit residual (documented, not observable)

A transferred array grows in place in the callee. When the callee exits with a
backend error, the copy-out is skipped. That growth therefore stays in the
caller's array instead of being discarded with a private copy. No construct
resumes a frame after a backend error, since Simple has no `catch` or `defer`:
the error unwinds every caller, so no Simple code can read the grown array.
`test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl` pins
this behaviour: the error leaves the caller and its caller, and a normal exit
copies the grown array out. A future catch/defer construct must revisit this.

## Gate at release e4d64318165 (2026-12-15)

Lane Stage 2 ea8161b7 (dfbdbaa41fd) against a release-only Stage 2 at the same
base (2afb6e20). Each probe ran 60k calls, six times, alternating which binary
ran first; the table gives medians, with the spread in brackets.

| probe | lane (s) | control (s) | time | RSS per call, warm 10k to 80k (lane / control) |
|---|---|---|---|---|
| B array arg, callee reads len | 12.70 [11.77-13.70] | 12.28 [11.58-12.87] | +3.4% | 41.09 / 40.96 KB |
| C `mut i64` | 12.84 [12.47-13.38] | 12.51 [12.02-13.18] | +2.6% | 42.67 / 42.13 |
| D `mut [i64]`, no write | 11.15 [10.84-12.53] | 10.67 [10.46-12.02] | +4.5% | 41.02 / 40.27 |
| F array arg, non-mut | 9.69 [9.53-11.10] | 9.38 [9.18-10.21] | +3.4% | 40.72 / 39.88 |
| K two plain args | 9.42 [9.20-10.69] | 9.41 [8.96-10.12] | +0.1% | 40.88 / 39.97 |
| G one scalar arg | 8.40 [8.14-9.39] | 7.96 [7.82-9.98] | +5.5% | 24.91 / 24.41 |

B was +16% in a single control-first run on 23dd474. The fix
(`4fe8d3c`/`372ad907210`) keeps HirExpr arguments off the per-call path: Stage 2
deep-copies an aggregate argument on entry to any callee that is not a
read-only leaf.

## Gate at release 3d55928d307 (2026-12-16)

Lane Stage 2 e0db2cc5 (6ff098a6732) against a release-only Stage 2 at the same
base (60436996). Each probe ran 60k calls, six times, alternating which binary
ran first; the table gives medians, with the spread in brackets. Other lanes
were loading the box, so the spreads are wide.

| probe | lane (s) | control (s) | time | RSS per call, warm 10k to 80k (lane / control) |
|---|---|---|---|---|
| B array arg, callee reads len | 15.67 [15.15-17.63] | 15.30 [12.77-19.91] | +2.4% | 41.08 / 40.95 KB |
| G one scalar arg | 10.24 [8.97-13.72] | 10.18 [8.78-12.32] | +0.6% | 24.91 / 24.41 |

All 9 lane Stage 2 specs pass, including the two-module write-verdict identity
spec. The control fails 1 frame-scope example and 3 of the 10 transfer
examples. The Fable probes n1, n3 and xm are correct on the lane; the control
loses the updates (for example n3 s3 `g=[1, 2]`, want `[1, 50, 2]`). n4 and the
cache-collision probe give the same, correct output on both.

## Targeted re-gate at release 0ba59107f31 (2026-12-16)

The seed changed after 3d55928d307 (stored-array copy planner, TODO 1384
ownership waves, runtime_native.c). Lane Stage 2 69edc018 (cabbe9c7368) and a
release-only Stage 2 307dce80 were built from the same base. B (60k calls),
one control-first pair: lane 16.94 s, control 16.80 s, a difference of +0.8%.
RSS per call over the warm 10k to 80k window: 41.08 KB on the lane, 40.95 KB on
the control. Spec and probe results match the 3d55928d307 run: all 9 lane
specs pass, and the control fails 1 frame-scope and 3 transfer examples.

## Targeted re-gate at release 2d441fb1ca9 (2026-12-16)

Lane Stage 2 `363388c1` (sha256 `363388c16441c92ef3e789bb2a6fcb3cf8d2597bbfd4062b765d623532eb8178`,
built from `136d0ad559c`) against a release-only Stage 2 control at the same base
(`13046336`, sha256 `13046336aa8d950898cdf647bb55ce4b6509d695bccfee8abbc0e85670645831`,
built from `2d441fb1ca9`). All 9 lane specs pass (control fails 1 frame-scope and
3 transfer examples); `interpreter_free_me_receiver_copyback_hir_spec` passes 4/4
on both. Fable probes `n1` (p1, p2, p4-p12), `n3` (s1-s9), `n4` (t1-t3), `xm/main`
(x1-x4), and `col/main` match expected outputs on the lane (control fails `n1`
p4/p8-p12, `n3` s3/s4/s6, and `xm/main` x1-x4).

Under `s2build.lock` (idle host, 3 alternating pairs of `B_60000.spl`):
- `B` (60k calls): lane `13.77 s` `[13.67-13.81]` (`13.77, 13.67, 13.81`) vs control `13.51 s` `[13.17-13.61]` (`13.61, 13.51, 13.17`), `+1.9%` median.
- RSS per call over the warm 10k to 80k window (`B_10000` to `B_80000`): lane `48.09 KB/call` (`698676 -> 4065300 KiB`) vs control `47.97 KB/call` (`697092 -> 4055204 KiB`), `+0.12 KB/call`.

Evidence: `~/.claude/handover/sub4-20261213/s2new_136d0ad/`.

## 2026-12-22 verification (linux_x86_64)

Still `verification_pending`. On Stage 2: live probe b=[1, 2, 3] c=[1, 2, 3, 5], interpreter_push_value_semantics_spec.spl 13/13, interpreter_push_result_alias_direct_spec.spl 13/13, interpreter_frame_scope_push_alias_direct_spec.spl 8/8 PASS. The other required check, interpreter_backend_walker_slice1_spec.spl, was killed at the 4G memory cap (exit 143) before any case ran, so TODO 1232 is not satisfied.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
