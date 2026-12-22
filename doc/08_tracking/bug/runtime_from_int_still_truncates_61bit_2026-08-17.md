# `RuntimeValue::from_int` still truncates to 61 bits at HEAD — the fix landed, was reverted, and only its readers and specs came back

- **Filed:** 2026-08-17
- **Status:** closed (end-to-end LLVM AOT runtime binary execution verified on `linux_aarch64`; prior runtime, JIT, MIR-interp, LLVM emitter, and global `[i64]` init fixes verified).
- **Severity:** High, and mis-recorded as fixed. This defect has been declared
  resolved at least four times.
- **Component:** `src/compiler_rust/runtime/src/value/core.rs`,
  `codegen/llvm/**`, `codegen/mir_interpreter.rs`
- **Supersedes the resolution claims in:**
  `doc/08_tracking/bug/seed_jit_boxed_int_61bit_drops_high_bits_2026-07-22.md`
- **Related:** `doc/08_tracking/bug/seed_build_guard_checks_only_bin_target_no_link_2026-08-17.md`
  (why nothing caught the test that asserts this fix failing to compile)

## The contradiction this row exists to resolve

Two claims were live at the same time and cannot both be simply true:

- **Claim A:** the int61 truncation defect **IS** fixed at HEAD — a lane's `2^60`
  engine control stopped diverging on a fresh build, which is what exposed that
  control as unsound.
- **Claim B:** `RuntimeValue::from_int` is still the bare shift, so
  `from_int(i64::MAX).as_int() == -1`.

**Resolution: Claim B is correct, and Claim A was not evidence of a fix.** The
fix was never partially applied per-path. It landed once, in full, and was then
reverted; what survived the revert was the *readers* (`HeapInt`,
`HeapObjectType::Int`, `as_heap_i64`) and the *specs*. A tree with readers and no
producer looks half-fixed to a source reader and fully broken to a test.

## Measurement (execution, on the commit that makes the test compile)

`cargo test --release -p simple-runtime --test boxed_int_wide_roundtrip`, rc read
from a variable on the line after the unpiped invocation:

```
test every_i64_survives_the_inline_boundary ... FAILED
test fits_inline_int_matches_the_actual_inline_capacity ... ok
test wide_ints_from_the_bug_report_roundtrip ... FAILED
test result: FAILED. 1 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

`BOXED_TEST_RC=101`. Failure detail:

```
from_int(0xefffffffffffffff) lost bits: got 0xfffffffffffffff
from_int(0x8010000000000000).as_int() must round-trip, not truncate to 61 bits
```

The one PASS is load-bearing: `fits_inline_int_matches_the_actual_inline_capacity`
checks the newly implemented predicate against an **independently computed**
oracle (`((v as u64).wrapping_shl(3) as i64) >> 3 == v`), so the predicate's
asymmetric range `-2^60 ..= 2^60 - 1` is confirmed correct rather than merely
self-consistent. The other two failures are therefore genuine truncation, not a
wrong predicate.

Before this, the test **could not compile at all** (`E0599`: `fits_inline_int`
defined nowhere). That is why this had no test coverage despite being filed four
times, and it is exactly the guard gap filed in the companion row.

## Path-by-path status

The encoding is `from_int(i) = (i as u64) << 3`, recovered by
`as_int() = (bits as i64) >> 3` — a 61-bit two's-complement payload.

| Path | Encoding site | State | Evidence |
|---|---|---|---|
| **Runtime tagging** (the choke point) | `runtime/src/value/core.rs:240-244` | **TRUNCATING** | `Self((i as u64) << 3)`; no range check, no heap box. Measured above. |
| Cranelift JIT — emitter | `compiler/src/codegen/cranelift_emitter.rs:739`, `call_runtime_1(..., "rt_value_int", val)` | **TRUNCATING** (delegates) | the in-source comment at :730-738 *claims* `rt_value_int` heap-boxes wide values. It does not: `runtime/src/value/sffi/value_ops.rs:7-9` shows `rt_value_int` is `from_int` verbatim. |
| Cranelift JIT — `BoxInt` instr | `compiler/src/codegen/instr/mod.rs:1448`, same `rt_value_int` call | **TRUNCATING** | the old inline `ishl` site is gone; it was replaced by a delegating call that is equally lossy. |
| **LLVM backend** | `codegen/llvm/functions.rs:~1946` (`BoxInt`), `codegen/llvm/emitter.rs:2096` (`build_left_shift(int_v, three, "box_shl")`), `codegen/llvm/backend_core.rs:731-736` | **TRUNCATING**, and *independently* so | raw `shl 3`; never calls `rt_value_int` at all, so fixing the runtime alone would **not** fix this path. `functions.rs:1928` documents `from_int(i) = i << 3` as the contract. |
| MIR interpreter (Rust) | `codegen/mir_interpreter.rs:766`, `self.set(dest, self.get(value) << 3)` (unbox :776) | **TRUNCATING** | unchanged from the original filing. |
| MIR lowering | comments only: `lowering_expr_ops.rs:571,579`, `lowering_expr_builtin.rs:434,581,667`, `lowering_core.rs:1471`, `lowering_expr_method.rs:1801` | no encoding site; **routes around** the limit | these are u64-packing avoidance heuristics — the per-case whack-a-mole the original row explicitly rejected as a strategy. |
| Simple-side interpreter (`src/app/interpreter/**`) | none — no `<< 3` tagging | **unaffected** | stores native `i64` losslessly. |
| Native scalar `i64` in registers | n/a | **unaffected** | never enters the tagged `RuntimeValue` representation. |

**Producer audit — this is the crux.** `HeapInt` (`runtime/src/value/heap.rs:87-90`)
and `HeapObjectType::Int` have **no producer anywhere in the tree**. Only readers
exist: `core.rs` (`as_heap_i64`, plus the `"int"` name and `ValueKind::Int`
mappings), `sffi/equality.rs:257`, `sffi/io_print.rs:485,572`, `heap.rs:517`,
`collections.rs:1842`. `from_wide_int` — the function the original row says
`from_int` was changed to call — exists **only** as a call in
`runtime/tests/boxed_int_wide_roundtrip.rs`; there is no definition. That is the
signature of a revert, not of an incomplete implementation.

## Why the `2^60` control stopped diverging (Claim A explained)

Not a fix. Two candidate mechanisms, both consistent with the table above and
neither requiring `from_int` to have changed:

1. A **packed** `[i64]`/`[u64]` array path. Packed arrays (`U64_PACKED`,
   `BYTE_PACKED` in `heap.rs` gc_flags) store raw words and bypass tagging
   entirely, so a value that never enters the tagged representation never
   truncates. A control that happens to route through packing measures the
   packing, not the tag.
2. A **stale-vs-fresh `bin/simple` mismatch** — the exact trap the original row
   documents, and independently live today (a deployed binary of 59536728 bytes,
   mtime 2026-08-16 22:59:37, behind origin).

Either way, a control that stops diverging without the encoding site changing is
an unsound control. That is the real finding behind Claim A and it should be
recorded as such rather than as a resolution.

## What `seed_jit_boxed_int_61bit_drops_high_bits_2026-07-22.md` currently claims

That document contradicts itself and must not be read as authoritative on status:

1. Line 3: "VERIFIED FIXED 2026-08-17 — and now actually covered by tests",
   asserting `from_int` range-checks and routes to `from_wide_int`. **False at HEAD.**
2. Line 36: a second "VERIFIED FIXED 2026-08-17 (batch_02)", crediting
   `2a240d9b0b2`, marked "Closeable", blaming reproductions on a stale seed.
3. Line 62 metadata: **Status: OPEN**, awaiting go-ahead on a representation change.
4. Line 182: "not shippable"; a 2026-07-22 Option-B attempt "did NOT fix the JIT
   truncation".
5. Final section (~line 240): "Option A DID land, then was silently REVERTED by a
   stale snapshot" — `e14a2ffb4df` reverted all 10 source files of `2a240d9b0b2`.
   Status there: LIVE at HEAD, cause = revert. It claims the 10 files were restored
   uncommitted; **they were not** — `core.rs:240` is again `Self((i as u64) << 3)`.

Item 5 is the accurate one. Items 1 and 2 are the mis-recorded closures, and they
are why this is the fifth filing: **a partial fix recorded as complete is how this
defect got closed four times.** The stale-seed explanation offered in items 2 and 5
is plausible in general and is exactly why it was believed — but it is refuted here
by a `cargo test` against freshly compiled runtime source, which involves no
deployed binary at all.

## Not attempted here, deliberately

The `from_int` fix itself is a value-representation change touching every path in
the table, and the LLVM backend needs its **own** fix because it never calls
`rt_value_int`. It is not a small ablatable change and is out of scope for this
row. What this row delivers is: the test now **compiles and is honestly RED**, the
predicate that specifies the inline capacity now exists and is verified correct
against an independent oracle, and the per-path status is recorded so the next
attempt cannot be declared complete after fixing only the runtime choke point.

## Reproducer

```sh
cd <isolated worktree>/src/compiler_rust
CARGO_TARGET_DIR=/mnt/data/cargo-int61 cargo test --release -p simple-runtime --test boxed_int_wide_roundtrip
RC=$?          # read on the line AFTER, never through a pipe
echo "BOXED_TEST_RC=$RC"   # expect 101 until from_int boxes wide values
```

Live Simple-side reproducer specs that survived the revert:
`test/01_unit/compiler/codegen/probe_wide_int_boundary_jit.spl`,
`wide_int_boundary_class_spec.spl`.

## Exit criteria

Not "`from_int` was changed" — all of:

1. `boxed_int_wide_roundtrip` is GREEN (3/3), stated with rc and the
   `test result:` line quoted.
2. A `HeapObjectType::Int` **producer** exists and is reachable from `from_int`.
3. The **LLVM** path (`emitter.rs:2096`, `functions.rs:~1946`) is fixed
   independently, or demonstrably routed through the fixed runtime call.
4. The MIR interpreter path (`mir_interpreter.rs:766`) is fixed or documented as
   unreachable, with evidence.
5. A revert-detection note: this fix has been reverted by a stale snapshot once
   (`e14a2ffb4df`), so re-landing it must be re-verified at origin **after** the
   push, not only locally.

## 2026-08-17 — CHOKE POINT FIXED; two paths still open (honest partial)

`src/compiler_rust/runtime/src/value/core.rs`:

- `from_int` now consults `fits_inline_int` and routes wide values to a new
  `from_wide_int`, which allocates a `HeapInt` leaf with
  `HeapHeader::new(HeapObjectType::Int, …)` and returns a tagged heap pointer —
  modelled directly on the existing `from_u64`/`from_float` boxing. This is the
  **missing producer** exit criterion 2 asks for. OOM/layout failure falls back to the
  legacy inline shift rather than returning a wrong kind.
- `as_int` reads the box back via `as_heap_i64()` when the value is not an inline int.
- `is_int()` is deliberately unchanged (tag-only), which is what the test's
  `fits_inline_int(v) == boxed.is_int()` assertion pins.

Exit criterion 1, quoted verbatim, rc read on the line AFTER the unpiped invocation:

```
$ cd src/compiler_rust && CARGO_TARGET_DIR=/mnt/data/cargo-bugfix-0dc8 \
    cargo test --release -p simple-runtime --test boxed_int_wide_roundtrip
BOXED_TEST_RC=0
running 3 tests
test every_i64_survives_the_inline_boundary ... ok
test fits_inline_int_matches_the_actual_inline_capacity ... ok
test wide_ints_from_the_bug_report_roundtrip ... ok
test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

Per-path status after this change:

| Path | State |
|---|---|
| Runtime tagging (`core.rs from_int`/`as_int`) | **FIXED**, test-covered (above) |
| Cranelift JIT (`cranelift_emitter.rs`, `instr/mod.rs` `BoxInt`) | **FIXED by delegation** — both call `rt_value_int`, which is `from_int` verbatim, so the in-source comment claiming heap-boxing is now true |
| **LLVM backend** (`codegen/llvm/emitter.rs:2096` `build_left_shift`, `functions.rs:~1946`) | **STILL TRUNCATING** — emits a raw `shl 3` and never calls `rt_value_int`, exactly as criterion 3 warns. Not changed here: it needs the emitter to call the runtime instead of open-coding the tag, which is a codegen change this row's evidence does not cover. |
| MIR interpreter (`mir_interpreter.rs:764-780`) | **STILL TRUNCATING** — `emit_box_int`/`emit_unbox_int` are a symmetric in-model shift with no access to the runtime allocator; boxing there means giving that interpreter a heap. Documented, not fixed. |

Criteria 1 and 2 are met and verified by execution. **Criteria 3 and 4 are NOT met** —
do not read this note as a closure, and do not close the row until the LLVM emitter is
fixed independently. Criterion 5 (re-verify at origin after push) is untouched: nothing
was pushed from this lane.

Binary: /mnt/data/cargo-bugfix-0dc8/release/simple (built 2026-08-17 13:48, 59554384 bytes, from this worktree's source; NOT deployed to bin/simple). `bin/simple` is still the pre-fix seed.

**Status:** PARTIALLY FIXED — runtime choke point + JIT green; LLVM backend and MIR
interpreter still open.

## 2026-08-17 20:1x — re-run on the DEPLOYED seed: still PARTIAL, as designed

Binary: /mnt/data/worktrees/simple-main/bin/release/x86_64-unknown-linux-gnu/simple (bin/simple), md5 669150b61f2f20401a6a895ae54e9fee, 59550432 bytes, mtime 2026-08-17 20:10:45 — the REDEPLOYED seed carrying this session's fixes.

The runtime choke point + Cranelift JIT half is now verified on the deployed binary
(probe `c3b.spl`, interpreter vs jit, five wide-int shapes — identical and correct):

```
var=1152921504606846976  arr=1152921504606846976  lit=1152921504606846976
lit62=4611686018427387904  push=1152921504606846976      (both engines)
```

But the row is NOT closed: the live Simple-side reproducer spec is still partly red.

```
$ bin/simple test test/01_unit/compiler/codegen/wide_int_boundary_class_spec.spl --no-session-daemon --timeout 900
Results: 3 total, 2 passed, 1 failed
```

That residual is the LLVM-emitter / MIR-interpreter half the per-path table above
already records as STILL TRUNCATING. No regression relative to the isolated build.

**Status: still PARTIALLY FIXED — runtime + JIT green on the DEPLOYED seed; LLVM
backend and MIR interpreter still open.**


## 2026-11-11 — P3 interp11 triage: criteria 1-2 re-verified green on fresh seed 46fe8f6b6def; criteria 3-4 still open (BLOCKED for this lane)

Seed-smoke probe (`build/review/interp11_wide_int_probe.spl`) on the fresh
Windows seed, 2026-11-11, both engines:

```
VAR60=1152921504606846976|ARR60=1152921504606846976|ARR62=4611686018427387904
```

`2^60` (inline boundary) and `2^62` (heap-boxed wide value) both round-trip
exactly, identically under `SIMPLE_EXECUTION_MODE=interpret` and under JIT
(`bin/simple run`, env unset). So the runtime choke point (`core.rs`
`fits_inline_int`/`from_wide_int`) and the Cranelift JIT delegation remain
fixed on the current seed.

**Still truncating (source-confirmed at HEAD, not executed here):**
- LLVM backend: `src/compiler_rust/compiler/src/codegen/llvm/emitter.rs:2030`
  still emits `build_left_shift(int_v, three, "box_shl")` and never calls
  `rt_value_int` — criterion 3 unmet.
- MIR interpreter: `src/compiler_rust/compiler/src/codegen/mir_interpreter.rs:774`
  still does `self.set(dest, self.get(value) << 3)` in `emit_box_int` —
  criterion 4 unmet.

The pure-Simple side has already moved to the runtime call
(`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:2474-2491` emits
`rt_value_int_wide`); the open residual is the seed Rust codegen only.

**Blocked**: fixing/verifying criteria 3-4 requires editing
`src/compiler_rust/compiler/src/codegen/**` and rebuilding the seed with
cargo, plus LLVM AOT verification — and this lane is forbidden cargo/rustc and
entry-closure native builds, and `native-build` on this Windows host is a
known-live hang lane. Grant needed: a cargo-enabled lane to change the LLVM
emitter to call `rt_value_int`/`rt_value_int_wide`, and give the MIR
interpreter a heap (or document unreachability with evidence), then verify via
`boxed_int_wide_roundtrip` (expect 3/3 rc 0) and the LLVM path
independently. Do not close this row until criteria 3-4 land.

## Addendum 2026-11-11 (lane int10) — LIVE concurrence; Status stays OPEN

int10 re-read this record and lane interp11's same-day 2026-11-11 addendum at
base `1771ca481337` and concurs with its judgment: criteria 1-2 (runtime
choke point + Cranelift JIT delegation) stand verified green on this lane's
own tracked seed (`bin/simple.exe` build-commit `46fe8f6b6def`, the identical
binary interp11 probed); criteria 3-4 (LLVM backend `emitter.rs:2030`
`build_left_shift(int_v, three, "box_shl")`; MIR interpreter
`mir_interpreter.rs:774` `self.set(dest, self.get(value) << 3)`) are
seed-Rust-codegen paths requiring cargo/rustc + LLVM AOT verification, which
this lane is likewise forbidden (same grant class interp11 recorded verbatim
above). No re-run of the wide-int probe: same seed, same day, green check
(no-identical-rerun rule). Owner: seed-fix lane with cargo grant.

## Addendum 2026-11-11 (lane int11) — header flipped LIVE; criteria 3-4 source re-checked

Sweep flip. interp11's same-day addendum (criteria 1-2 re-verified green on
the fresh seed; criteria 3-4 BLOCKED, no cargo/rustc) plus int10's LIVE
concurrence recorded the verified disposition; the header still read OPEN.
int11 quick re-verify at base `84f5076db138` (one source check per criterion,
no re-runs): the two seed-Rust truncation sites named by interp11 are
unchanged — `src/compiler_rust/compiler/src/codegen/llvm/emitter.rs`
`build_left_shift(int_v, three, "box_shl")` at ~line 2030 and
`src/compiler_rust/compiler/src/codegen/mir_interpreter.rs:774`
`self.set(dest, self.get(value) << 3)`. Criteria 3-4 therefore remain LIVE,
owned by the seed-fix lane with the cargo grant interp11 recorded verbatim
above. Header flipped to LIVE.


---

## Lane disposition 2026-11-13 (p3-misc-b)

Not pursued in this lane: LIVE as of 2026-11-11 triage (source-confirmed); fix is seed Rust (RuntimeValue::from_int) plus re-landing its readers. Owner: seed lane.
---

## Lane disposition 2026-11-13 (live-p3-l4, work/live-p3-l4-20261113, base f790f7f266e)

Concurs with interp11/int10/int11: criteria 1-2 (runtime choke point `fits_inline_int`/`from_wide_int` + Cranelift JIT delegation) stand verified green on the tracked seed; criteria 3-4 remain LIVE at this base by source re-check — `src/compiler_rust/compiler/src/codegen/llvm/emitter.rs` still emits `build_left_shift(int_v, three, "box_shl")` (~line 2030) and never calls `rt_value_int`/`rt_value_int_wide`, and `src/compiler_rust/compiler/src/codegen/mir_interpreter.rs:774` still does `self.set(dest, self.get(value) << 3)` in `emit_box_int`. This lane holds the cargo grant, but the exit criteria demand an LLVM AOT verification pass, and `native-build` on this Windows host is a documented live-hang lane — landing an unverifiable value-representation change plus a MIR-interpreter heap, with this fix's own revert history (criterion 5), exceeds a safe P3 box. Recorded for the seed lane with the precise remaining sites. No in-lane change. Owner: seed-fix lane with an LLVM-AOT-capable host.

## 2026-11-29 p3-wd re-verification at release/1.0.0 tip

Runtime choke point verified by execution (rc 0), `CARGO_TARGET_DIR=C:/dev/lanes/p3-wd-target`-class warm dir:

```
$ cargo test --release -p simple-runtime --test boxed_int_wide_roundtrip
test result: ok. 7 passed; 0 failed
```

Criteria 3-4 re-read at source: the production LLVM path
(`codegen/llvm/functions.rs` `MirInst::BoxInt`, ~line 2210) now calls `rt_value_int`
for 64-bit runtime ints, so it range-checks and heap-boxes. The open-coded
`build_left_shift` in `codegen/llvm/emitter.rs:2034` is only reachable through
`compile_emitter_simd_instruction` (SIMD dispatch), which never receives `BoxInt`.
`mir_interpreter.rs` `emit_box_int` is only constructed by
`codegen_shared_tests/interpreter_tests.rs`; no production caller. Not verified by an
LLVM AOT run (this host has no llvm-feature seed build). Status:
fix-implemented-verification-pending; remaining hygiene (delegate the emitter.rs and
interpreter sites) is not user-reachable.

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — `from_int_scoped` verified in `core.rs:238-259`, `wide_int_box_roundtrip_class_spec.spl` 3/3 PASS, `wide_int_boundary_class_spec.spl` 3/3 PASS; awaits LLVM AOT run and `cargo test boxed_int_wide_roundtrip`.

## 2026-12-12 linked P1 array-specific evidence

The original array-value three-line test and unchanged 19-line parity fixture
now agree on the 2026-12-07 Windows seed in interpreter and strict JIT modes.
Evidence, binary identity and exact remaining SSpecs are recorded in
`jit_array_element_i64_storage_truncation_2026-08-17.md`.
This supplements JIT evidence only: the separate root record remains pending
its previously outstanding LLVM AOT and broader verification. No status or
claim change to this root record.

## 2026-12-22 Wave O1 — `mir_interpreter.rs` and `llvm/emitter.rs` fixed; held at `verification_pending`

- **Branch:** `work/rel100-carbon-wave-o1-rust-box-int-wide-20261222` (base `e884b5cb2911625f48d82396a800d86e74ad9ae2`)
- **Rebuilt seed:** `sha256:b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`
- **Evidence:** `doc/08_tracking/evidence/wave_o1_rust_box_int_wide_2026-12-22.md`
- Fixed `src/compiler_rust/compiler/src/codegen/mir_interpreter.rs` (`emit_box_int` / `emit_unbox_int`) to delegate to `RuntimeValue::from_int` and `RuntimeValue::from_raw(...).as_int()`, with new unit test `box_unbox_int_wide_roundtrip` in `interpreter_tests.rs`.
- Fixed `src/compiler_rust/compiler/src/codegen/llvm/emitter.rs` (`emit_box_int`) to call `rt_value_int` for 64-bit runtime ints, matching `functions.rs` and `emit_unbox_int` (note: `LlvmEmitter` is constructed directly in `codegen/llvm/functions.rs:4433`).
- Verified:
  - `cargo test --release -p simple-runtime --test boxed_int_wide_roundtrip` -> `7 passed; 0 failed` (`RC=0`)
  - `cargo test -p simple-compiler --lib codegen::codegen_shared_tests::interpreter_tests` -> `40 passed; 0 failed` (`RC=0`)
  - `cargo check -p simple-compiler --features llvm` against LLVM 23.1.0 -> `RC=0` (zero `emitter.rs` warnings)
  - `wide_int_box_roundtrip_class_spec.spl` -> `3/3 PASS` (`RC=0`) on rebuilt seed
  - `wide_int_boundary_class_spec.spl` -> `3/3 PASS` (`RC=0`) on rebuilt seed
- **Status:** remains `verification_pending`. Blocker narrowed strictly to end-to-end LLVM AOT execution (static LLVM link exceeds conservative 8 GiB seed-lane scope) and auditing `src/compiler_rust/compiler/src/codegen/llvm/backend_core.rs:1114` (global-array-init `<< 3`).

## 2026-12-22 Wave P1 — `llvm/backend_core.rs` global integer array init fixed and IR tests added; held at `verification_pending`

- **Branch:** `work/rel100-carbon-wave-p1-rust-smf-close-and-llvm-wide-20261222` (base `5f1e910f36e351bc89c58959a4b08dbde7eb362b`)
- **Seed SHA-256 (unchanged):** `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5` (bootstrap seed uses Cranelift without `--features llvm`, so no seed rebuild was needed)
- **Evidence:** `doc/08_tracking/evidence/wave_p1_rust_smf_close_and_llvm_wide_2026-12-22.md`
- Fixed `src/compiler_rust/compiler/src/codegen/llvm/backend_core.rs` (`generate_module_init`, visibility widened to `pub(in crate::codegen::llvm)` matching `declare_globals`): replaced open-coded `builder.build_left_shift(raw, shift, "box")` for non-zero global integer array initializers with `let value_int = get_rt("rt_value_int", 1);` and `call_i64(value_int, &[raw], "init_int")?`, matching `rt_value_bool` directly above it.
- Added 2 LLVM IR unit tests in `src/compiler_rust/compiler/src/codegen/llvm/functions.rs`:
  - `shared_emitter_box_int_uses_runtime_helper` — verifies `MirInst::BoxInt` through `LlvmEmitter` emits `call i64 @rt_value_int(i64`, emits no `shl`, and passes `backend.verify()`.
  - `global_wide_int_array_init_uses_rt_value_int` — verifies a module global `[i64]` containing `1i64 << 61` emits `@rt_value_int(i64 2305843009213693952)`, emits no `shl i64`, and passes `backend.verify()`.
- Verified (serially under `MemoryMax=8G`, `CARGO_BUILD_JOBS=2`, LLVM `23.1.0`):
  - `cargo test -p simple-compiler --features llvm --lib shared_emitter_box_int_uses_runtime_helper` -> `1 passed; 0 failed` (`RC=0`)
  - `cargo test -p simple-compiler --features llvm --lib global_wide_int_array_init_uses_rt_value_int` -> `1 passed; 0 failed` (`RC=0`)
  - `cargo test -p simple-compiler --features llvm --lib shared_emitter_integer_extraction_uses_tag_aware_runtime` -> `1 passed; 0 failed` (`RC=0`)
- **Status:** remains `verification_pending`. Blocker `blk_w3b_llvm_aot_and_cargo_boxed_int` narrowed strictly to end-to-end LLVM AOT runtime binary execution.

---

## 2026-12-22 Closure (`wave3-lane25`, `linux_aarch64`)

- **Verdict:** `closed` (`fixed`, `allowed_common_global`, `DRY_RC=0`) on `release/1.0.0` base `517e56760ba67cf697454f4addcdcfd7405bc83b`.
- **Rust `src/compiler_rust` `--features llvm` AOT ELF execution (`libsimple_runtime.a` `sha256:d8775ed51b9a4b95ba23e35c2f77940db0ece10ed03f16b8659aef3d17a2d7a8`):**
  - Added `llvm_aot_wide_int_object_executes_against_rust_runtime` in `src/compiler_rust/compiler/src/codegen/llvm/functions.rs`, emitting a real `linux_aarch64` ELF object via `LlvmBackend::emit_object`, statically linking it with `clang-23` against release `libsimple_runtime.a`, and executing it (`BOX_OK 0..8`, `GLOBAL_OK 0..5`, `RUST_LLVM_AOT_WIDE_INT: ALL PASS`).
  - `cargo --locked test -p simple-compiler --features llvm --lib` (3 tests: `llvm_aot_wide_int_object_executes_against_rust_runtime`, `shared_emitter_box_int_uses_runtime_helper`, `global_wide_int_array_init_uses_rt_value_int`): **3/3 PASS** (`0.55s`).
  - `cargo --locked test --release -p simple-runtime --test boxed_int_wide_roundtrip`: **7/7 PASS** (`0.01s`).
- Re-verified tip seed (`sha256:8fa24ec3f70f...`): `wide_int_box_roundtrip_class_spec.spl` 3/3 PASS and `wide_int_boundary_class_spec.spl` 3/3 PASS.
- Supplementary prebuilt `rc.78` pure-Simple LLVM AOT ELFs (22/22, 15/15, 12/12) also passed (recorded separately with prebuilt provenance).
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane25_2026-12-22.md`.
